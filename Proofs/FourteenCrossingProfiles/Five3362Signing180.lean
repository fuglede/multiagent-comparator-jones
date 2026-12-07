import Proofs.FourteenCrossingProfiles.Five3362Order180Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order180Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order180Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing180 : rejects remainingOrders[180]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order180Slice0, order180Slice235, order180Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
