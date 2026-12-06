import Proofs.FourteenCrossingProfiles.Five2273OrderInputs

namespace Jones.FourteenCrossing.Five2273

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects35 : (batchOrders 35).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five2273
