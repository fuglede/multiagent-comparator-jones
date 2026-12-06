import Proofs.FourteenCrossingProfiles.Five3263OrderInputs

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck0 :
    ((orders.drop 0).take 40).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 0).take 13 := by decide +kernel

end Jones.FourteenCrossing.Five3263
