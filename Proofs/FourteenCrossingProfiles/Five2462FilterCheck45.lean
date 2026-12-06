import Proofs.FourteenCrossingProfiles.Five2462OrderInputs

namespace Jones.FourteenCrossing.Five2462

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck45 :
    ((orders.drop 45).take 45).filter (fun r => !(cyclicExclusions 4).contains r) =
      (remainingOrders.drop 34).take 40 := by decide +kernel

end Jones.FourteenCrossing.Five2462
