import Proofs.FourteenCrossingProfiles.Five5324OrderInputs

namespace Jones.FourteenCrossing.Five5324

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects40 : (batchOrders 40).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five5324
