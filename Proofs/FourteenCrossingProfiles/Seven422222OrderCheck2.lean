import Proofs.FourteenCrossingProfiles.Seven422222OrderInputs

namespace Jones.FourteenCrossing.Seven422222Order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects2 : rejects 128 = true := by decide +kernel

end Jones.FourteenCrossing.Seven422222Order
