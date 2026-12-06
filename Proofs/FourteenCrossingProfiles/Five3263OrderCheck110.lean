import Proofs.FourteenCrossingProfiles.Five3263OrderInputs

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects110 : (batchOrders 110).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five3263
