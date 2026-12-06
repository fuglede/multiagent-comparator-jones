import Proofs.FourteenCrossingProfiles.Five3623OrderInputs

namespace Jones.FourteenCrossing.Five3623

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects32 : (batchOrders 32).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five3623
