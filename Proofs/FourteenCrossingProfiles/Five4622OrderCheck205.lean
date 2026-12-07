import Proofs.FourteenCrossingProfiles.Five4622OrderInputs

namespace Jones.FourteenCrossing.Five4622

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects205 : (batchOrders 205).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five4622
