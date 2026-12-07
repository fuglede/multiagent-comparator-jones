import Proofs.ThirteenCrossingProfile22522.CheckOrder24
import Proofs.ThirteenCrossingProfile22522.CheckOrder25

namespace Jones.ThirteenCrossing.Profile22522

def seed12 : List Nat := [0, 1, 0, 2, 2, 1, 2, 2, 2]

def orders12 : List (List Nat) := [[0, 1, 0, 2, 2, 1, 3, 2, 4, 3, 2, 2, 4],
  [0, 1, 0, 2, 3, 2, 1, 2, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 2, 1, 3, 2, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 2, 1, 2, 3, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 2, 1, 4, 3, 2, 2, 2, 4, 3],
  [0, 1, 0, 2, 2, 1, 3, 2, 2, 2, 4, 3, 4],
  [0, 1, 0, 2, 2, 1, 2, 4, 3, 2, 2, 4, 3],
  [0, 1, 0, 2, 2, 1, 2, 3, 2, 2, 4, 3, 4]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkSeed12 : ordersFromSeeds 5 3 [2,2,5,2,2] [seed12] = orders12 := by
  decide +kernel

theorem checkBatch12 : (batch12.all fun r => (signedPackedCandidates6 r []).all knownResidual) = true := by
  unfold batch12
  apply List.all_eq_true.mpr
  intro r listed
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
  rcases listed with rfl | rfl
  · exact checkOrder24
  · exact checkOrder25


end Jones.ThirteenCrossing.Profile22522
