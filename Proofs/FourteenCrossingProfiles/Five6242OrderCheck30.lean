import Proofs.FourteenCrossingProfiles.Five6242OrderInputs

namespace Jones.FourteenCrossing.Five6242

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects30 : (batchOrders 30).all rejects = true := by decide +kernel

end Jones.FourteenCrossing.Five6242
