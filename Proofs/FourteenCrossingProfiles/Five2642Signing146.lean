import Proofs.FourteenCrossingProfiles.Five2642OrderInputs

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing146 : rejects remainingOrders[146]! = true := by
  decide +kernel

end Jones.FourteenCrossing.Five2642
