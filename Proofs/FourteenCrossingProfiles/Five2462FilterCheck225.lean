import Proofs.FourteenCrossingProfiles.Five2462OrderInputs

namespace Jones.FourteenCrossing.Five2462

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck225 :
    ((orders.drop 225).take 45).filter (fun r => !(cyclicExclusions 4).contains r) =
      (remainingOrders.drop 189).take 36 := by decide +kernel

end Jones.FourteenCrossing.Five2462
