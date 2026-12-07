import Proofs.FourteenCrossingProfiles.Five7322OrderInputs

namespace Jones.FourteenCrossing.Five7322

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects20 : (batchOrders 20).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five7322
