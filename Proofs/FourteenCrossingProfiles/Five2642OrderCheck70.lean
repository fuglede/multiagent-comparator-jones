import Proofs.FourteenCrossingProfiles.Five2642OrderInputs

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects70 : (batchOrders 70).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five2642
