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

private def localMove (a b before after : BraidWord n) (fuel : Nat) :
    Option (PLift (Equivalent (a ++ after) (before ++ b))) :=
  if equal : a ++ after = before ++ b then
    some ⟨equal ▸ Equivalent.refl (a ++ after)⟩
  else if same : a = b ∧ after = before ∧ far a after = true then
    some ⟨same.1 ▸ same.2.1 ▸ far_commute same.2.2⟩
  else if accepted : rightReverseWalkCheck (a ++ after) (before ++ b) fuel = true then
    some ⟨rightReverseWalkCheck_sound accepted⟩
  else none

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
    let here ← localMove active replacement first step.nextFrame fuel
    let next ← run fuel last rest step.nextFrame steps
    return ⟨replacement ++ next.target, by
      have tail := next.sound.context active []
      have head := here.down.context [] next.target
      have combined : Equivalent (active ++ (rest ++ last)) (first ++ (replacement ++ next.target)) := by
        exact (by simpa only [List.append_nil,List.append_assoc] using tail :
          Equivalent (active ++ (rest ++ last)) (active ++ (step.nextFrame ++ next.target))).trans
          (by simpa only [List.nil_append,List.append_assoc] using head)
      have full : active ++ rest = word := List.take_append_drop step.length word
      rw [← List.append_assoc, full] at combined
      exact combined⟩

/-- Every successful closed transport yields a Markov equivalence. -/
def apply (word frame : BraidWord n) (intervals : List (Interval n)) (fuel : Nat) :
    Option (BraidReduction.Reached word) :=
  (run fuel frame word frame intervals).map fun result =>
    ⟨result.target,markov_of_intertwines result.sound⟩

end Jones.BraidCompactTransport
