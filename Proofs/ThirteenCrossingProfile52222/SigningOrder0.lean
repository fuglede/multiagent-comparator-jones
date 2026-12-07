import Proofs.ThirteenCrossingProfile52222.Orders
import Proofs.ThirteenCrossingProfile52222.Replays

namespace Jones.ThirteenCrossing.Profile52222

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkOrder0 : (signedPackedCandidates6 order0 []).all knownResidual = true := by
  decide +kernel

end Jones.ThirteenCrossing.Profile52222
