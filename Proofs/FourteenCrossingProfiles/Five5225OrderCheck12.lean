import Proofs.FourteenCrossingProfiles.Five5225OrderInputs

namespace Jones.FourteenCrossing.Five5225

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects12 : (batchOrders 12).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five5225
