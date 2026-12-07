import Proofs.BraidReductionReplay
import Proofs.BraidRightReversing
import Proofs.SignedBraidStairs

/-! Replay fixed-width Artin patches and changes of the braid cut. -/

namespace Jones.BraidWindowReplay

inductive Edit (n : Nat) where
  | replace (start length : Nat) (replacement : BraidWord n) (fuel : Nat)
  | insertDistant (start length : Nat) (crossing : Crossing n)
  | cycle (cut : Nat)

private abbrev distant (c d : Crossing n) : Prop :=
  c.index.val+1 < d.index.val ∨ d.index.val+1 < c.index.val

/-- Cancel inverse letters across a word whose crossings are all distant. -/
theorem cancelDistant (c : Crossing n) (middle : BraidWord n)
    (far : ∀ d ∈ middle, distant c d) :
    SignedArtin.Equivalent (c :: middle ++ [⟨c.index,c.sign.flip⟩]) middle := by
  induction middle with
  | nil => exact .step (.cancel c.index c.sign)
  | cons d rest ih =>
    have first := (SignedArtin.commute_signed c.index d.index c.sign d.sign
      (far d List.mem_cons_self)).context [] (rest ++ [⟨c.index,c.sign.flip⟩])
    have second := (ih (fun x hx => far x (List.mem_cons_of_mem _ hx))).context [d] []
    exact (by simpa only [List.nil_append,List.cons_append] using first :
      SignedArtin.Equivalent (c :: d :: rest ++ [⟨c.index,c.sign.flip⟩])
        (d :: c :: rest ++ [⟨c.index,c.sign.flip⟩])).trans (by simpa using second)

/-- Commute the first and last marked letters toward the middle one,
then perform the specified length-three Artin rewrite. -/
theorem braidBetween (left right : BraidWord n) (a b c : Crossing n) (replacement : BraidWord n)
    (clearLeft : ∀ d ∈ left, distant a d) (clearRight : ∀ d ∈ right, distant c d)
    (braid : SignedArtin.Equivalent [a,b,c] replacement) :
    SignedArtin.Equivalent (a::(left ++ b::(right ++ [c]))) (left ++ replacement ++ right) := by
  have moveLeft := (SignedBraidStairs.commute_words [a] left (by
    intro x member y inLeft
    obtain rfl := List.mem_singleton.mp member
    exact clearLeft y inLeft)).context [] (b::(right ++ [c]))
  have moveRight := (SignedBraidStairs.commute_words right [c] (by
    intro x inRight y member
    obtain rfl := List.mem_singleton.mp member
    exact (clearRight x inRight).symm)).context (left ++ [a,b]) []
  have exposed : SignedArtin.Equivalent (a::(left ++ b::(right ++ [c]))) (left ++ [a,b,c] ++ right) := by
    have first : SignedArtin.Equivalent (a::(left ++ b::(right ++ [c])))
        (left ++ a::b::(right ++ [c])) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using moveLeft
    have second : SignedArtin.Equivalent (left ++ a::b::(right ++ [c])) (left ++ [a,b,c] ++ right) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using moveRight
    exact first.trans second
  exact exposed.trans (braid.context left right)

/-- Replay a braid relation on three ordered positions in a word,
commuting its outer marked letters inward through distant crossings. -/
def braidAt (word : BraidWord n) (first second third : Nat) : Option (BraidReduction.Reached word) := do
  let a ← word[first]?
  let b ← word[second]?
  let c ← word[third]?
  let front := word.take first
  let left := (word.drop (first+1)).take (second-first-1)
  let right := (word.drop (second+1)).take (third-second-1)
  let back := word.drop (third+1)
  if shape : word = front ++ a::(left ++ b::(right ++ c::back)) then
    if same : c.index = a.index then
      if adjacent : a.index.val+1 = b.index.val ∨ b.index.val+1 = a.index.val then
        if far : (left.all fun d => decide (distant a d)) = true ∧
            (right.all fun d => decide (distant c d)) = true then
          let replacement ← SignedArtin.braidReplacement a.index b.index a.sign b.sign c.sign adjacent
          let changed := front ++ left ++ replacement.val ++ right ++ back
          have matched : (⟨a.index,c.sign⟩ : Crossing n) = c := by rw [← same]
          have move := (braidBetween left right a b c replacement.val
            (fun d h => of_decide_eq_true (List.all_eq_true.mp far.1 d h))
            (fun d h => of_decide_eq_true (List.all_eq_true.mp far.2 d h))
            (by simpa only [matched] using replacement.property)).context front back
          return ⟨changed,by
            rw [shape]
            simpa only [changed,List.append_assoc,List.cons_append,List.nil_append] using move.markov⟩
        else none
      else none
    else none
  else none

private def insertDistant (word : BraidWord n) (start length : Nat) (c : Crossing n) :
    Option (BraidReduction.Reached word) :=
  let front := word.take start
  let rest := word.drop start
  let middle := rest.take length
  let back := rest.drop length
  if checked : (middle.all (fun d => decide (distant c d))) = true then
    let change := cancelDistant c middle (fun d member => of_decide_eq_true
      (List.all_eq_true.mp checked d member))
    some ⟨front ++ (c :: middle ++ [⟨c.index,c.sign.flip⟩]) ++ back, by
      have step := (change.symm.context front back).markov
      have split : front ++ middle ++ back = word := by
        simp only [front,middle,back,rest,List.append_assoc,List.take_append_drop]
      exact split ▸ step⟩
  else none

private def replace (word : BraidWord n) (start length : Nat) (replacement : BraidWord n)
    (fuel : Nat) : Option (BraidReduction.Reached word) :=
  let front := word.take start
  let rest := word.drop start
  let middle := rest.take length
  let back := rest.drop length
  if checked : SignedArtin.rightReverseWalkCheck middle replacement fuel = true then
    some ⟨front ++ replacement ++ back, by
      have step := ((SignedArtin.rightReverseWalkCheck_sound checked).context front back).markov
      have split : front ++ middle ++ back = word := by
        simp only [front,middle,back,rest,List.append_assoc,List.take_append_drop]
      exact split ▸ step⟩
  else none

def apply (word : BraidWord n) : Edit n → Option (BraidReduction.Reached word)
  | .replace start length replacement fuel => replace word start length replacement fuel
  | .insertDistant start length crossing => insertDistant word start length crossing
  | .cycle cut => BraidReduction.replay word [.cycle cut]

def replay (word : BraidWord n) : List (Edit n) → Option (BraidReduction.Reached word)
  | [] => some ⟨word,.refl _⟩
  | edit :: edits => do
    let first ← apply word edit
    let rest ← replay first.target edits
    return ⟨rest.target,first.sound.trans rest.sound⟩

def check (source target : BraidWord n) (edits : List (Edit n)) : Bool :=
  (replay source edits).any fun r => decide (r.target = target)

theorem check_sound {source target : BraidWord n} {edits : List (Edit n)}
    (checked : check source target edits = true) : MarkovEquivalent ⟨n,source⟩ ⟨n,target⟩ := by
  cases run : replay source edits with
  | none => simp [check,run] at checked
  | some result =>
    have same : result.target = target := by simpa [check,run] using checked
    exact same ▸ result.sound

end Jones.BraidWindowReplay
