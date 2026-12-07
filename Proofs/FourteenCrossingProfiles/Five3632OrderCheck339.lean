import Proofs.FourteenCrossingProfiles.Five3632OrderInputs

namespace Jones.FourteenCrossing.Five3632

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects339 : (batchOrders 339).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five3632
