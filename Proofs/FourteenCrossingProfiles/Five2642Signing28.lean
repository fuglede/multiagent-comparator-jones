import Proofs.FourteenCrossingProfiles.Five2642Order28Slice0
import Proofs.FourteenCrossingProfiles.Five2642Order28Slice235

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing28 : rejects remainingOrders[28]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order28Slice0, order28Slice235, True.intro⟩

end Jones.FourteenCrossing.Five2642
