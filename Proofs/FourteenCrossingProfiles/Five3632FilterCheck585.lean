import Proofs.FourteenCrossingProfiles.Five3632OrderInputs

namespace Jones.FourteenCrossing.Five3632

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck585 :
    ((orders.drop 585).take 8).filter (fun r => !(cyclicExclusions 4).contains r) =
      (remainingOrders.drop 356).take 6 := by decide +kernel

end Jones.FourteenCrossing.Five3632
