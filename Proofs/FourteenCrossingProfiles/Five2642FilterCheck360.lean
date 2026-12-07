import Proofs.FourteenCrossingProfiles.Five2642OrderInputs

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck360 :
    ((orders.drop 360).take 23).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 269).take 15 := by decide +kernel

end Jones.FourteenCrossing.Five2642
