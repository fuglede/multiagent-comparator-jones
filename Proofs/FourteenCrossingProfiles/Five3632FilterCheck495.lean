import Proofs.FourteenCrossingProfiles.Five3632OrderInputs

namespace Jones.FourteenCrossing.Five3632

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck495 :
    ((orders.drop 495).take 45).filter (fun r => !(cyclicExclusions 4).contains r) =
      (remainingOrders.drop 305).take 27 := by decide +kernel

end Jones.FourteenCrossing.Five3632
