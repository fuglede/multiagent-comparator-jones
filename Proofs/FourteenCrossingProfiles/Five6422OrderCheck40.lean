import Proofs.FourteenCrossingProfiles.Five6422OrderInputs

namespace Jones.FourteenCrossing.Five6422

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects40 : (batchOrders 40).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five6422
