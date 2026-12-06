import Proofs.FourteenCrossingProfiles.Five3434OrderInputs

namespace Jones.FourteenCrossing.Five3434

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects33 : (batchOrders 33).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five3434
