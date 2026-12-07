import Proofs.FourteenCrossingProfiles.Five2642OrderInputs

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck200 :
    ((orders.drop 200).take 40).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 153).take 30 := by decide +kernel

end Jones.FourteenCrossing.Five2642
