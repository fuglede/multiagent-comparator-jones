import Proofs.FourteenCrossingProfiles.Five3362Signing240
import Proofs.FourteenCrossingProfiles.Five3362Signing241

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects240 : (batchOrders 240).all rejects = true := by
  have batch : batchOrders 240 = [remainingOrders[240]!, remainingOrders[241]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing240, signing241, True.intro⟩

end Jones.FourteenCrossing.Five3362
