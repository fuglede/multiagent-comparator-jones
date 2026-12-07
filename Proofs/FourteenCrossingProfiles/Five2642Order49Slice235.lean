import Proofs.FourteenCrossingFiveSigningSlices
import Proofs.FourteenCrossingProfiles.Five2642OrderInputs

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem order49Slice235 : FiveBandCases.checkSigningSlice hints replayCodes remainingOrders[49]! (235, 235) = true := by
  decide +kernel

end Jones.FourteenCrossing.Five2642
