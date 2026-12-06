import Proofs.FourteenCrossingProfiles.Five3362Signing218
import Proofs.FourteenCrossingProfiles.Five3362Signing219

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects218 : (batchOrders 218).all rejects = true := by
  have batch : batchOrders 218 = [remainingOrders[218]!, remainingOrders[219]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing218, signing219, True.intro⟩

end Jones.FourteenCrossing.Five3362
