import Proofs.FourteenCrossingProfiles.Five3632OrderInputs

namespace Jones.FourteenCrossing.Five3632

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck225 :
    ((orders.drop 225).take 45).filter (fun r => !(cyclicExclusions 4).contains r) =
      (remainingOrders.drop 139).take 32 := by decide +kernel

end Jones.FourteenCrossing.Five3632
