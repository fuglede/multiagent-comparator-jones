import Proofs.FourteenCrossingProfileBatches
import Proofs.ThirteenCrossingHintedProfiles.Table

/-! Fourteen-crossing profiles with a long block at the first generator. -/

namespace Jones.FourteenCrossing

open AdjacentProjection ThirteenCrossing

private def entries7223 : List (List Nat × List LoweringHint) := [
  ([0, 0, 0, 0, 1, 0, 0, 0, 3, 3, 2, 1, 3, 2], [⟨9,0,0,1,5⟩]),
  ([0, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 3, 3, 2], [⟨5,3,3,4,9⟩]),
  ([0, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 3, 2, 3], [⟨5,3,3,4,9⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 3, 3, 2, 3], [⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 3, 2, 3, 3], [⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 2], [⟨9,0,0,1,5⟩]),
  ([0, 0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 2], [⟨7,1,1,2,7⟩]),
  ([0, 0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 3], [⟨7,1,1,2,7⟩]),
  ([0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 3], [⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 3], [⟨10,0,0,0,4⟩])
]

/-- Lowering hints for the five-strand profile with multiplicities 7, 2, 2, 3. -/
def hints7223 (r : List Nat) : List LoweringHint :=
  (entries7223.lookup r).getD (loweringHints (decodeIndices 4 r))

theorem hints7223_checked (r : List Nat) :
    (hints7223 r).all (checkLoweringHint (decodeIndices 4 r)) = true := by
  apply ThirteenCrossing.HintedProfiles.lookupHints_checked 4 entries7223
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem covered8222 : PackedOrdersCovered 4 (ordersFor 4 [8,2,2,2]) (fun _ => []) := by
  apply packedOrdersCovered_of_maximalRunCheck 4 (Or.inl rfl) _ _ (fun _ => []) (fun _ => rfl)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem covered7223 : PackedOrdersCovered 4 (ordersFor 4 [7,2,2,3]) hints7223 := by
  apply packedOrdersCovered_of_maximalRunCheck 4 (Or.inl rfl) _ _ (fun _ => []) (fun _ => rfl)
  decide +kernel

end Jones.FourteenCrossing
