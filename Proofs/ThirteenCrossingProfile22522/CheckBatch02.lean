import Proofs.ThirteenCrossingProfile22522.CheckOrder04
import Proofs.ThirteenCrossingProfile22522.CheckOrder05

namespace Jones.ThirteenCrossing.Profile22522

def seed02 : List Nat := [0, 2, 2, 1, 0, 2, 2, 2, 1]

def orders02 : List (List Nat) := []

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkSeed02 : ordersFromSeeds 5 3 [2,2,5,2,2] [seed02] = orders02 := by
  decide +kernel

theorem checkBatch02 : (batch02.all fun r => (signedPackedCandidates6 r []).all knownResidual) = true := by
  unfold batch02
  apply List.all_eq_true.mpr
  intro r listed
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
  rcases listed with rfl | rfl
  · exact checkOrder04
  · exact checkOrder05


end Jones.ThirteenCrossing.Profile22522
