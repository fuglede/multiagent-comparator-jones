import Proofs.FourteenCrossingProfiles.Five4244OrderInputs

namespace Jones.FourteenCrossing.Five4244

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects45 : (batchOrders 45).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five4244
