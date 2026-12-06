import Proofs.FourteenCrossingProfiles.Five3362Order240Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order240Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order240Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing240 : rejects remainingOrders[240]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order240Slice0, order240Slice235, order240Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
