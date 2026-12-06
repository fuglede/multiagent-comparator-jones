import Proofs.FourteenCrossingProfiles.Five6323OrderInputs

namespace Jones.FourteenCrossing.Five6323

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects35 : (batchOrders 35).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five6323
