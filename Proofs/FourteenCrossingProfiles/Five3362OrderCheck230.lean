import Proofs.FourteenCrossingProfiles.Five3362Signing230
import Proofs.FourteenCrossingProfiles.Five3362Signing231

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects230 : (batchOrders 230).all rejects = true := by
  have batch : batchOrders 230 = [remainingOrders[230]!, remainingOrders[231]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing230, signing231, True.intro⟩

end Jones.FourteenCrossing.Five3362
