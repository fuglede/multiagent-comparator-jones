import Proofs.ThirteenCrossingProfile22522.CheckOrder26
import Proofs.ThirteenCrossingProfile22522.CheckOrder27

namespace Jones.ThirteenCrossing.Profile22522

def seed13 : List Nat := [0, 1, 0, 2, 1, 2, 2, 2, 2]

def orders13 : List (List Nat) := [[0, 1, 0, 2, 1, 3, 2, 4, 3, 2, 2, 2, 4],
  [0, 1, 0, 2, 1, 4, 3, 2, 2, 4, 3, 2, 2],
  [0, 1, 0, 2, 1, 3, 2, 2, 4, 3, 2, 2, 4],
  [0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 2, 2, 4],
  [0, 1, 0, 2, 1, 4, 3, 2, 2, 2, 4, 3, 2],
  [0, 1, 0, 2, 1, 3, 2, 2, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 1, 2, 4, 3, 2, 2, 4, 3, 2],
  [0, 1, 0, 2, 1, 2, 3, 2, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 1, 2, 2, 4, 3, 2, 4, 3, 2],
  [0, 1, 0, 2, 1, 2, 2, 3, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 1, 4, 3, 2, 2, 2, 2, 4, 3],
  [0, 1, 0, 2, 1, 3, 2, 2, 2, 2, 4, 3, 4],
  [0, 1, 0, 2, 1, 2, 4, 3, 2, 2, 2, 4, 3],
  [0, 1, 0, 2, 1, 2, 3, 2, 2, 2, 4, 3, 4],
  [0, 1, 0, 2, 1, 2, 2, 4, 3, 2, 2, 4, 3],
  [0, 1, 0, 2, 1, 2, 2, 3, 2, 2, 4, 3, 4],
  [0, 1, 0, 2, 1, 2, 2, 2, 4, 3, 2, 4, 3],
  [0, 1, 0, 2, 1, 2, 2, 2, 3, 2, 4, 3, 4]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkSeed13 : ordersFromSeeds 5 3 [2,2,5,2,2] [seed13] = orders13 := by
  decide +kernel

theorem checkBatch13 : (batch13.all fun r => (signedPackedCandidates6 r []).all knownResidual) = true := by
  unfold batch13
  apply List.all_eq_true.mpr
  intro r listed
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
  rcases listed with rfl | rfl
  · exact checkOrder26
  · exact checkOrder27


end Jones.ThirteenCrossing.Profile22522
