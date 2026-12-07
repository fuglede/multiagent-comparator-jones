import Proofs.FourteenCrossingProfiles.Five3434OrderInputs

namespace Jones.FourteenCrossing.Five3434

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects18 : (batchOrders 18).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five3434
