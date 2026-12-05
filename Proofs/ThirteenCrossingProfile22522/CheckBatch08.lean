import Proofs.ThirteenCrossingProfile22522.Orders
import Proofs.ThirteenCrossingProfile22522.Candidates

namespace Jones.ThirteenCrossing.Profile22522

def seed08 : List Nat := [0, 2, 2, 1, 0, 2, 1, 2, 2]

def orders08 : List (List Nat) := []

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkSeed08 : ordersFromSeeds 5 3 [2,2,5,2,2] [seed08] = orders08 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkBatch08 : (batch08.all fun r => (signedPackedCandidates6 r []).all knownResidual) = true := by
  decide +kernel

end Jones.ThirteenCrossing.Profile22522
