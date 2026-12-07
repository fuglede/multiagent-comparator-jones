import Proofs.FourteenCrossingProfiles.Five2642Order11Slice0
import Proofs.FourteenCrossingProfiles.Five2642Order11Slice235
import Proofs.FourteenCrossingProfiles.Five2642Order11Slice470

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing11 : rejects remainingOrders[11]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order11Slice0, order11Slice235, order11Slice470, True.intro⟩

end Jones.FourteenCrossing.Five2642
