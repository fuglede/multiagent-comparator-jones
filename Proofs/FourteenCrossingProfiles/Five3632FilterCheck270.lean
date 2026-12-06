import Proofs.FourteenCrossingProfiles.Five3632OrderInputs

namespace Jones.FourteenCrossing.Five3632

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck270 :
    ((orders.drop 270).take 45).filter (fun r => !(cyclicExclusions 4).contains r) =
      (remainingOrders.drop 171).take 30 := by decide +kernel

end Jones.FourteenCrossing.Five3632
