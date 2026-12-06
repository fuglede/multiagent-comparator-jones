import Proofs.FourteenCrossingProfiles.Five3362OrderInputs

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects94 : (batchOrders 94).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five3362
