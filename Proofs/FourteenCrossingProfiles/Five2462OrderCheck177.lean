import Proofs.FourteenCrossingProfiles.Five2462OrderInputs

namespace Jones.FourteenCrossing.Five2462

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects177 : (batchOrders 177).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five2462
