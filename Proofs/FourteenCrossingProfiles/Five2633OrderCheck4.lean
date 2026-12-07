import Proofs.FourteenCrossingProfiles.Five2633OrderInputs

namespace Jones.FourteenCrossing.Five2633

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects4 : (batchOrders 4).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five2633
