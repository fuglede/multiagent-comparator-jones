import Proofs.ThirteenCrossingProfile22522.Orders
import Proofs.ThirteenCrossingProfile22522.Candidates

namespace Jones.ThirteenCrossing.Profile22522

def seed07 : List Nat := [0, 1, 0, 2, 2, 2, 2, 1, 2]

def orders07 : List (List Nat) := [[0, 1, 0, 2, 3, 2, 2, 2, 1, 2, 4, 3, 4],
  [0, 1, 0, 2, 2, 3, 2, 2, 1, 2, 4, 3, 4],
  [0, 1, 0, 2, 2, 2, 4, 3, 2, 1, 2, 4, 3],
  [0, 1, 0, 2, 2, 2, 3, 2, 1, 2, 4, 3, 4]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkSeed07 : ordersFromSeeds 5 3 [2,2,5,2,2] [seed07] = orders07 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkBatch07 : (batch07.all fun r => (signedPackedCandidates6 r []).all knownResidual) = true := by
  decide +kernel

end Jones.ThirteenCrossing.Profile22522
