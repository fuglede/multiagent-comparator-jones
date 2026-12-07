import Proofs.FourteenCrossingProfiles.Five2372OrderInputs

namespace Jones.FourteenCrossing.Five2372

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects104 : (batchOrders 104).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five2372
