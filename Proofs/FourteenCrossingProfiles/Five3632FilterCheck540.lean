import Proofs.FourteenCrossingProfiles.Five3632OrderInputs

namespace Jones.FourteenCrossing.Five3632

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck540 :
    ((orders.drop 540).take 45).filter (fun r => !(cyclicExclusions 4).contains r) =
      (remainingOrders.drop 332).take 24 := by decide +kernel

end Jones.FourteenCrossing.Five3632
