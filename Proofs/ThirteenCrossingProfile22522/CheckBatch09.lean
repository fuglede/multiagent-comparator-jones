import Proofs.ThirteenCrossingProfile22522.Orders
import Proofs.ThirteenCrossingProfile22522.Candidates

namespace Jones.ThirteenCrossing.Profile22522

def seed09 : List Nat := [0, 2, 1, 0, 2, 2, 1, 2, 2]

def orders09 : List (List Nat) := []

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkSeed09 : ordersFromSeeds 5 3 [2,2,5,2,2] [seed09] = orders09 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkBatch09 : (batch09.all fun r => (signedPackedCandidates6 r []).all knownResidual) = true := by
  decide +kernel

end Jones.ThirteenCrossing.Profile22522
