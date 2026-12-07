import Proofs.FourteenCrossingProfiles.Five5234OrderInputs

namespace Jones.FourteenCrossing.Five5234

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects12 : (batchOrders 12).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five5234
