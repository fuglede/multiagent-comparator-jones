import Proofs.FourteenCrossingProfiles.Five4622OrderInputs

namespace Jones.FourteenCrossing.Five4622

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects167 : (batchOrders 167).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five4622
