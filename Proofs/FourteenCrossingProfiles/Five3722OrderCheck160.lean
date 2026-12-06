import Proofs.FourteenCrossingProfiles.Five3722OrderInputs

namespace Jones.FourteenCrossing.Five3722

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects160 : (batchOrders 160).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five3722
