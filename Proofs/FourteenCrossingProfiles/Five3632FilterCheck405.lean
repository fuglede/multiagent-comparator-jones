import Proofs.FourteenCrossingProfiles.Five3632OrderInputs

namespace Jones.FourteenCrossing.Five3632

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck405 :
    ((orders.drop 405).take 45).filter (fun r => !(cyclicExclusions 4).contains r) =
      (remainingOrders.drop 252).take 24 := by decide +kernel

end Jones.FourteenCrossing.Five3632
