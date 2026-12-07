import Proofs.FourteenCrossingProfiles.Five2282OrderInputs

namespace Jones.FourteenCrossing.Five2282

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects12 : (batchOrders 12).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five2282
