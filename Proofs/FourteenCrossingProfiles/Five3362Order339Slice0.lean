import Proofs.FourteenCrossingFiveSigningSlices
import Proofs.FourteenCrossingProfiles.Five3362OrderInputs

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem order339Slice0 : FiveBandCases.checkSigningSlice hints replayCodes remainingOrders[339]! (0, 235) = true := by
  decide +kernel

end Jones.FourteenCrossing.Five3362
