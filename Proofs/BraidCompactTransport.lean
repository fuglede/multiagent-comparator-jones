import Proofs.BraidReductionReplay
import Proofs.BraidRightReversing
import Proofs.SignedBraidStairs

/-! Transport a braid word through successive cuts. The certificate
stores the length of each consumed window and only records its
replacement when that window changes. -/

namespace Jones.BraidCompactTransport

open SignedArtin SignedBraidStairs

structure Interval (n : Nat) where
  length : Nat
  replacement : Option (BraidWord n)
  nextFrame : BraidWord n

private abbrev distant (c d : Crossing n) : Prop :=
  c.index.val+1 < d.index.val ∨ d.index.val+1 < c.index.val

private def far (a b : BraidWord n) : Bool :=
  a.all fun c => b.all fun d => decide (distant c d)

private theorem far_commute {a b : BraidWord n} (checked : far a b = true) :
    Equivalent (a ++ b) (b ++ a) := by
  apply commute_words
  intro c hc d hd
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked c hc) d hd)

private def localCheck (a b before after : BraidWord n) (fuel : Nat) : Bool :=
  decide (a ++ after = before ++ b) ||
    (decide (a = b) && decide (after = before) && far a after) ||
    rightReverseWalkCheck (a ++ after) (before ++ b) fuel

private theorem localCheck_sound {a b before after : BraidWord n} {fuel : Nat}
    (checked : localCheck a b before after fuel = true) :
    Equivalent (a ++ after) (before ++ b) := by
  simp only [localCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with (equal | ⟨⟨sameWord,sameFrame⟩,apart⟩) | accepted
  · exact equal ▸ Equivalent.refl (a ++ after)
  · exact sameWord ▸ sameFrame ▸ far_commute apart
  · exact rightReverseWalkCheck_sound accepted

private structure Progress (word first last : BraidWord n) where
  target : BraidWord n
  sound : Equivalent (word ++ last) (first ++ target)

private def run (fuel : Nat) (last : BraidWord n) :
    (word first : BraidWord n) → List (Interval n) → Option (Progress word first last)
  | word,first,[] =>
    if done : word = [] ∧ first = last then
      some ⟨[],by simp only [done.1,done.2,List.nil_append,List.append_nil]; exact .refl _⟩
    else none
  | word,first,step :: steps => do
    let active := word.take step.length
    let rest := word.drop step.length
    let replacement := step.replacement.getD active
    if verified : localCheck active replacement first step.nextFrame fuel = true then
      let next ← run fuel last rest step.nextFrame steps
      return ⟨replacement ++ next.target, by
        have tail := next.sound.context active []
        have head := (localCheck_sound verified).context [] next.target
        have combined : Equivalent (active ++ (rest ++ last)) (first ++ (replacement ++ next.target)) := by
          exact (by simpa only [List.append_nil,List.append_assoc] using tail :
            Equivalent (active ++ (rest ++ last)) (active ++ (step.nextFrame ++ next.target))).trans
            (by simpa only [List.nil_append,List.append_assoc] using head)
        have full : active ++ rest = word := List.take_append_drop step.length word
        rw [← List.append_assoc, full] at combined
        exact combined⟩
    else none

private def runWords (fuel : Nat) (last : BraidWord n) :
    (word first : BraidWord n) → List (Interval n) → Option (BraidWord n)
  | word,first,[] =>
    if word = [] ∧ first = last then some [] else none
  | word,first,step :: steps => do
    let active := word.take step.length
    let replacement := step.replacement.getD active
    if localCheck active replacement first step.nextFrame fuel then
      let next ← runWords fuel last (word.drop step.length) step.nextFrame steps
      return replacement ++ next
    else none

private theorem runWords_eq (fuel : Nat) (last word first : BraidWord n) (steps : List (Interval n)) :
    runWords fuel last word first steps = (run fuel last word first steps).map Progress.target := by
  induction steps generalizing word first with
  | nil =>
    by_cases done : word = [] ∧ first = last <;> simp [runWords,run,done]
  | cons step steps ih =>
    by_cases ok : localCheck (word.take step.length) (step.replacement.getD (word.take step.length))
        first step.nextFrame fuel = true
    · simp only [runWords,run,ok,ite_true,dite_eq_left]
      rw [ih]
      cases run fuel last (word.drop step.length) step.nextFrame steps <;> rfl
    · simp [runWords,run,ok]

/-- Every successful closed transport yields a Markov equivalence. -/
def apply (word frame : BraidWord n) (intervals : List (Interval n)) (fuel : Nat) :
    Option (BraidReduction.Reached word) :=
  (run fuel frame word frame intervals).map fun result =>
    ⟨result.target,markov_of_intertwines result.sound⟩

/-- Carry only the output word during a closed transport. -/
def applyWords (word frame : BraidWord n) (intervals : List (Interval n)) (fuel : Nat) :
    Option (BraidWord n) :=
  runWords fuel frame word frame intervals

theorem applyWords_eq (word frame : BraidWord n) (intervals : List (Interval n)) (fuel : Nat) :
    applyWords word frame intervals fuel = (apply word frame intervals fuel).map BraidReduction.Reached.target := by
  rw [applyWords,runWords_eq]
  simp only [apply,Option.map_map,Function.comp_def]

end Jones.BraidCompactTransport
