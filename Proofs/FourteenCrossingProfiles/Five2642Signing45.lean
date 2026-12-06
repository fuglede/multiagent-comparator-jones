import Proofs.FourteenCrossingProfiles.Five2642Order45Slice0
import Proofs.FourteenCrossingProfiles.Five2642Order45Slice235
import Proofs.FourteenCrossingProfiles.Five2642Order45Slice470

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing45 : rejects remainingOrders[45]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order45Slice0, order45Slice235, order45Slice470, True.intro⟩

end Jones.FourteenCrossing.Five2642
