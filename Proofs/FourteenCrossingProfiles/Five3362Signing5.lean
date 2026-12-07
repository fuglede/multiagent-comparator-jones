import Proofs.FourteenCrossingProfiles.Five3362Order5Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order5Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order5Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing5 : rejects remainingOrders[5]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order5Slice0, order5Slice235, order5Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
