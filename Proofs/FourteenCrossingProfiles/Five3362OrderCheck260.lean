import Proofs.FourteenCrossingProfiles.Five3362Signing260
import Proofs.FourteenCrossingProfiles.Five3362Signing261

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects260 : (batchOrders 260).all rejects = true := by
  have batch : batchOrders 260 = [remainingOrders[260]!, remainingOrders[261]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing260, signing261, True.intro⟩

end Jones.FourteenCrossing.Five3362
