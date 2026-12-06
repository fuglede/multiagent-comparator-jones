import Proofs.FourteenCrossingProfiles.Five3263Order102Slice0
import Proofs.FourteenCrossingProfiles.Five3263Order102Slice240

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects102 : (batchOrders 102).all rejects = true := by
  have batch : batchOrders 102 = [remainingOrders[102]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [240, 240])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order102Slice0, order102Slice240, True.intro⟩

end Jones.FourteenCrossing.Five3263
