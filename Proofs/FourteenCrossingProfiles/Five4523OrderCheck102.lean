import Proofs.FourteenCrossingProfiles.Five4523OrderInputs

namespace Jones.FourteenCrossing.Five4523

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects102 : (batchOrders 102).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five4523
