import Proofs.ThirteenCrossingProfile22522.Orders
import Proofs.ThirteenCrossingProfile22522.Candidates

namespace Jones.ThirteenCrossing.Profile22522

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkBatch16 : (batch16.all fun r => (signedPackedCandidates6 r []).all knownResidual) = true := by
  decide +kernel

end Jones.ThirteenCrossing.Profile22522
