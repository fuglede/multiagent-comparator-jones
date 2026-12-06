import Proofs.FourteenCrossingProfiles.Five4523OrderInputs

namespace Jones.FourteenCrossing.Five4523

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects108 : (batchOrders 108).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five4523
