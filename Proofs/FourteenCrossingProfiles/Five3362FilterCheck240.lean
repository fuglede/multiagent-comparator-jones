import Proofs.FourteenCrossingProfiles.Five3362OrderInputs

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck240 :
    ((orders.drop 240).take 40).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 103).take 17 := by decide +kernel

end Jones.FourteenCrossing.Five3362
