import Proofs.FourteenCrossingProfiles.Five3362Order200Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order200Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order200Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing200 : rejects remainingOrders[200]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order200Slice0, order200Slice235, order200Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
