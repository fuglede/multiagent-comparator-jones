import Proofs.FourteenCrossingProfiles.Five3362Signing314
import Proofs.FourteenCrossingProfiles.Five3362Signing315

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects314 : (batchOrders 314).all rejects = true := by
  have batch : batchOrders 314 = [remainingOrders[314]!, remainingOrders[315]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing314, signing315, True.intro⟩

end Jones.FourteenCrossing.Five3362
