import Proofs.FourteenCrossingProfiles.Five3362OrderInputs

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck800 :
    ((orders.drop 800).take 13).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 366).take 10 := by decide +kernel

end Jones.FourteenCrossing.Five3362
