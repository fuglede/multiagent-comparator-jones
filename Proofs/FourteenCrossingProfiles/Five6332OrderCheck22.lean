import Proofs.FourteenCrossingProfiles.Five6332OrderInputs

namespace Jones.FourteenCrossing.Five6332

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects22 : (batchOrders 22).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five6332
