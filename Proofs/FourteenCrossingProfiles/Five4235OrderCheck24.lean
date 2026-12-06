import Proofs.FourteenCrossingProfiles.Five4235OrderInputs

namespace Jones.FourteenCrossing.Five4235

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects24 : (batchOrders 24).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five4235
