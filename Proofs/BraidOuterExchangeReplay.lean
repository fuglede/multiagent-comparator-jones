import Proofs.BraidArtinTransport
import Proofs.BraidExchange
import Proofs.BraidRowRotation

/-! Replay an outer exchange between two lists of row rotations. -/

namespace Jones.BraidOuterExchangeReplay

open SignedArtin

/-- Rotate the two endpoints to expose the outer crossings, then
verify the remaining fixed-width conjugacy by transport. -/
structure Edit (n : Nat) where
  rotateSource : List BraidRowRotation.Edit
  rotateTarget : List BraidRowRotation.Edit
  first : Nat
  second : Nat
  frame : BraidWord (n+1)
  intervals : List (Interval (n+1))
  fuel : Nat

private def reachExchange (source : BraidWord (n+1)) (edit : Edit n) :
    Option (BraidReduction.Reached source) := do
  let first ← BraidRowRotation.replay source edit.rotateSource
  let last ← BraidExchange.exchangeAt first.target edit.first edit.second
  return ⟨last.val,first.sound.trans last.property⟩

private def exchangeCheck (source : BraidWord (n+1)) (edit : Edit n) : Bool :=
  (reachExchange source edit).any (fun r => decide (r.target = sourceWord edit.intervals))

def check (source target : BraidWord (n+1)) (edit : Edit n) : Bool :=
  exchangeCheck source edit &&
    transportCheck edit.fuel edit.frame edit.frame edit.intervals &&
    BraidRowRotation.check target (targetWord edit.intervals) edit.rotateTarget

private theorem exchangeCheck_sound {source : BraidWord (n+1)} {edit : Edit n}
    (checked : exchangeCheck source edit = true) :
    MarkovEquivalent ⟨n+1,source⟩ ⟨n+1,sourceWord edit.intervals⟩ := by
  cases run : reachExchange source edit with
  | none => simp [exchangeCheck,run] at checked
  | some result =>
    have same : result.target = sourceWord edit.intervals := by simpa [exchangeCheck,run] using checked
    exact same ▸ result.sound

theorem check_sound {source target : BraidWord (n+1)} {edit : Edit n}
    (checked : check source target edit = true) : MarkovEquivalent ⟨n+1,source⟩ ⟨n+1,target⟩ := by
  simp only [check,Bool.and_eq_true] at checked
  obtain ⟨⟨sourceOK,transportOK⟩,targetOK⟩ := checked
  exact (exchangeCheck_sound sourceOK).trans
    ((transportCheck_markov transportOK).trans (BraidRowRotation.check_sound targetOK).symm)

end Jones.BraidOuterExchangeReplay
