import Proofs.FourteenCrossingProfiles.Five3263OrderInputs

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck80 :
    ((orders.drop 80).take 40).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 34).take 9 := by decide +kernel

end Jones.FourteenCrossing.Five3263
