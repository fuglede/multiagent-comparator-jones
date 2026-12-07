import Proofs.FourteenCrossingProfiles.Five7232OrderInputs

namespace Jones.FourteenCrossing.Five7232

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects3 : (batchOrders 18).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five7232
