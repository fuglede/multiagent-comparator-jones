import Proofs.FourteenCrossingProfiles.Five3362Signing64
import Proofs.FourteenCrossingProfiles.Five3362Signing65

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects64 : (batchOrders 64).all rejects = true := by
  have batch : batchOrders 64 = [remainingOrders[64]!, remainingOrders[65]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing64, signing65, True.intro⟩

end Jones.FourteenCrossing.Five3362
