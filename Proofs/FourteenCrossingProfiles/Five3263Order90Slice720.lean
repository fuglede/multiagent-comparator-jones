import Proofs.FourteenCrossingFiveSigningSlices
import Proofs.FourteenCrossingProfiles.Five3263OrderInputs

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem order90Slice720 : FiveBandCases.checkSigningSlice hints replayCodes remainingOrders[90]! (720, 240) = true := by
  decide +kernel

end Jones.FourteenCrossing.Five3263
