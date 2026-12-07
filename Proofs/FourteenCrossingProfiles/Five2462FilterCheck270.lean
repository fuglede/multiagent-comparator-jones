import Proofs.FourteenCrossingProfiles.Five2462OrderInputs

namespace Jones.FourteenCrossing.Five2462

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem filterCheck270 :
    ((orders.drop 270).take 34).filter (fun r => !(cyclicExclusions 4).contains r) =
      (remainingOrders.drop 225).take 24 := by decide +kernel

end Jones.FourteenCrossing.Five2462
