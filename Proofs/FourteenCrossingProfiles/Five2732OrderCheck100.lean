import Proofs.FourteenCrossingProfiles.Five2732OrderInputs

namespace Jones.FourteenCrossing.Five2732

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects100 : (batchOrders 100).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five2732
