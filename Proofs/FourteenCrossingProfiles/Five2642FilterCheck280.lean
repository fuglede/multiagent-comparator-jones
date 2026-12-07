import Proofs.FourteenCrossingProfiles.Five2642OrderInputs

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck280 :
    ((orders.drop 280).take 40).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 212).take 29 := by decide +kernel

end Jones.FourteenCrossing.Five2642
