import Proofs.FourteenCrossingProfiles.Five3362Signing346
import Proofs.FourteenCrossingProfiles.Five3362Signing347

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects346 : (batchOrders 346).all rejects = true := by
  have batch : batchOrders 346 = [remainingOrders[346]!, remainingOrders[347]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing346, signing347, True.intro⟩

end Jones.FourteenCrossing.Five3362
