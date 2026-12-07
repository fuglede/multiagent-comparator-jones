import Proofs.FourteenCrossingProfiles.Five3263OrderInputs

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck200 :
    ((orders.drop 200).take 38).filter (fun r => !exclusions.contains r) =
      (remainingOrders.drop 85).take 28 := by decide +kernel

end Jones.FourteenCrossing.Five3263
