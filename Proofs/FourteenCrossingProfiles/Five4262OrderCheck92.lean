import Proofs.FourteenCrossingProfiles.Five4262OrderInputs

namespace Jones.FourteenCrossing.Five4262

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects92 : (batchOrders 92).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five4262
