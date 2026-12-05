import Proofs.BraidReductionReplay
import Proofs.LeftDestabilization

/-! Replay certificates that change the strand count at either end of a braid. -/

namespace Jones.BraidMarkovReplay

open LeftDestabilization (left_stabilization shiftCrossing)

inductive Edit where
  | fixed (gaps : Nat) (edits : List (BraidReduction.Edit gaps))
  | stabilize (cut : Nat) (left : Bool) (sign : Sign)
  | trim (cut : Nat) (left : Bool)

private structure Reached (b : Braid) where
  target : Braid
  sound : MarkovEquivalent b target

private def rotate (w : BraidWord n) (cut : Nat) : BraidWord n := w.drop cut ++ w.take cut

private theorem rotate_sound (w : BraidWord n) (cut : Nat) :
    MarkovEquivalent ⟨n,w⟩ ⟨n,rotate w cut⟩ := by
  have move := MarkovStep.cycle (w.take cut) (w.drop cut)
  rw [List.take_append_drop] at move
  exact .step move

private def addOuter (left : Bool) (w : BraidWord n) (sign : Sign) : BraidWord (n+1) :=
  if left then w.map shiftCrossing ++ [⟨0,sign⟩] else w.map Crossing.widen ++ [⟨Fin.last n,sign⟩]

private theorem addOuter_sound (left : Bool) (w : BraidWord n) (sign : Sign) :
    MarkovEquivalent ⟨n,w⟩ ⟨n+1,addOuter left w sign⟩ := by
  cases left
  · exact .step (.stabilize w sign)
  · exact (left_stabilization w sign).symm

private def lowerCrossing (left : Bool) (c : Crossing (n+1)) : Option (Crossing n) :=
  let index := if left then c.index.val - 1 else c.index.val
  if valid : index < n then some ⟨⟨index,valid⟩,c.sign⟩ else none

private def trimOuter (w : BraidWord (n+1)) (cut : Nat) (left : Bool) :
    Option (Reached ⟨n+1,w⟩) := do
  let rotated := rotate w (cut+1)
  let c ← rotated.getLast?
  let smaller := rotated.dropLast.filterMap (lowerCrossing left)
  if eq : addOuter left smaller c.sign = rotated then
    some ⟨⟨n,smaller⟩, (rotate_sound w (cut+1)).trans (by
      change MarkovEquivalent ⟨n+1,rotated⟩ ⟨n,smaller⟩
      rw [← eq]
      exact (addOuter_sound left smaller c.sign).symm)⟩
  else none

private def perform : (b : Braid) → Edit → Option (Reached b)
  | ⟨n,w⟩, .fixed gaps edits =>
    if h : gaps = n then
      (BraidReduction.replay w (h ▸ edits)).map fun result =>
        ⟨⟨n,result.target⟩,result.sound⟩
    else none
  | ⟨n,w⟩, .stabilize cut left sign =>
    some ⟨⟨n+1,addOuter left (rotate w cut) sign⟩,
      (rotate_sound w cut).trans (addOuter_sound left (rotate w cut) sign)⟩
  | ⟨0,_⟩, .trim _ _ => none
  | ⟨_n+1,w⟩, .trim cut left => trimOuter w cut left

private def replay (source : Braid) : List Edit → Option (Reached source)
  | [] => some ⟨source,.refl _⟩
  | step :: steps => do
    let ⟨middle,first⟩ ← perform source step
    let ⟨target,rest⟩ ← replay middle steps
    return ⟨target,first.trans rest⟩

/-- Check the result of a width-changing Markov replay against a Boolean condition. -/
def checkTo (source : Braid) (goal : Braid → Bool) (edits : List Edit) : Bool :=
  (replay source edits).any fun result => goal result.target

theorem checkTo_sound {source : Braid} {goal : Braid → Bool} {edits : List Edit}
    (accepted : checkTo source goal edits = true) :
    ∃ target, MarkovEquivalent source target ∧ goal target = true := by
  cases h : replay source edits with
  | none => simp [checkTo,h] at accepted
  | some result => exact ⟨result.target,result.sound,by simpa [checkTo,h] using accepted⟩

/-- Check for a Markov replay to the one-strand braid. -/
def checkUnknot (source : Braid) (edits : List Edit) : Bool :=
  checkTo source (fun b => b.gaps == 0) edits

theorem checkUnknot_sound {source : Braid} {edits : List Edit}
    (accepted : checkUnknot source edits = true) : IsUnknot source := by
  obtain ⟨⟨n,word⟩,move,goal⟩ := checkTo_sound accepted
  have eq : n = 0 := beq_iff_eq.mp goal
  subst n
  cases word with
  | nil => exact move
  | cons c _ => exact Fin.elim0 c.index

end Jones.BraidMarkovReplay
