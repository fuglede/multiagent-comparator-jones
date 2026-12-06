import Proofs.FourteenCrossingProfiles.Five4244OrderInputs

namespace Jones.FourteenCrossing.Five4244

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects65 : (batchOrders 65).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five4244
