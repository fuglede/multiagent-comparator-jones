import Proofs.FourteenCrossingFiveSigningSlices
import Proofs.FourteenCrossingProfiles.Five3263OrderInputs

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem order102Slice240 : FiveBandCases.checkSigningSlice hints replayCodes remainingOrders[102]! (240, 240) = true := by
  decide +kernel

end Jones.FourteenCrossing.Five3263
