import Proofs.FourteenCrossingProfiles.Five3362Order303Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order303Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order303Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing303 : rejects remainingOrders[303]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order303Slice0, order303Slice235, order303Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
