import Proofs.BraidReductionReplay
import Proofs.BraidRightReversing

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
