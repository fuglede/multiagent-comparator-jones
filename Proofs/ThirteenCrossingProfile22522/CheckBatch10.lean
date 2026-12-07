import Proofs.ThirteenCrossingProfile22522.CheckOrder20
import Proofs.ThirteenCrossingProfile22522.CheckOrder21

namespace Jones.ThirteenCrossing.Profile22522

def seed10 : List Nat := [0, 1, 0, 2, 2, 2, 1, 2, 2]

def orders10 : List (List Nat) := [[0, 1, 0, 2, 3, 2, 2, 1, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 2, 4, 3, 2, 1, 2, 4, 3, 2],
  [0, 1, 0, 2, 2, 3, 2, 1, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 2, 2, 1, 3, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 2, 4, 3, 2, 1, 2, 2, 4, 3],
  [0, 1, 0, 2, 2, 3, 2, 1, 2, 2, 4, 3, 4]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkSeed10 : ordersFromSeeds 5 3 [2,2,5,2,2] [seed10] = orders10 := by
  decide +kernel

theorem checkBatch10 : (batch10.all fun r => (signedPackedCandidates6 r []).all knownResidual) = true := by
  unfold batch10
  apply List.all_eq_true.mpr
  intro r listed
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
  rcases listed with rfl | rfl
  · exact checkOrder20
  · exact checkOrder21


end Jones.ThirteenCrossing.Profile22522
