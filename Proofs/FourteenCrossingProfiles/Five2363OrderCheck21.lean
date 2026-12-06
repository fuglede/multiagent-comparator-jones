import Proofs.FourteenCrossingProfiles.Five2363OrderInputs

namespace Jones.FourteenCrossing.Five2363

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects21 : (batchOrders 21).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five2363
