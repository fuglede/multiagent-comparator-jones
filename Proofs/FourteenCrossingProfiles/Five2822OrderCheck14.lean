import Proofs.FourteenCrossingProfiles.Five2822OrderInputs

namespace Jones.FourteenCrossing.Five2822

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects14 : (batchOrders 14).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five2822
