import Proofs.FourteenCrossingProfiles.Five3263Order10Slice0
import Proofs.FourteenCrossingProfiles.Five3263Order10Slice240
import Proofs.FourteenCrossingProfiles.Five3263Order10Slice480
import Proofs.FourteenCrossingProfiles.Five3263Order10Slice720

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects10 : (batchOrders 10).all rejects = true := by
  have batch : batchOrders 10 = [remainingOrders[10]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [240, 240, 240, 240])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order10Slice0, order10Slice240, order10Slice480, order10Slice720, True.intro⟩

end Jones.FourteenCrossing.Five3263
