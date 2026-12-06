import Proofs.FourteenCrossingProfiles.Five2642OrderInputs

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck80 :
    ((orders.drop 80).take 40).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 56).take 33 := by decide +kernel

end Jones.FourteenCrossing.Five2642
