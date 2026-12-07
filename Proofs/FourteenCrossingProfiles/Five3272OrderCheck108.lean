import Proofs.FourteenCrossingProfiles.Five3272OrderInputs

namespace Jones.FourteenCrossing.Five3272

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects108 : (batchOrders 108).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five3272
