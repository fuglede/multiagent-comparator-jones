import Proofs.FourteenCrossingProfiles.Five3263OrderInputs

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck120 :
    ((orders.drop 120).take 40).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 43).take 27 := by decide +kernel

end Jones.FourteenCrossing.Five3263
