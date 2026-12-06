import Proofs.FourteenCrossingProfiles.Five5252OrderInputs

namespace Jones.FourteenCrossing.Five5252

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects22 : (batchOrders 22).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five5252
