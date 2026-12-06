import Proofs.FourteenCrossingProfiles.Five3362Order79Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order79Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order79Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing79 : rejects remainingOrders[79]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order79Slice0, order79Slice235, order79Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
