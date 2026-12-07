import Proofs.FourteenCrossingProfiles.Five3362Signing302
import Proofs.FourteenCrossingProfiles.Five3362Signing303

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects302 : (batchOrders 302).all rejects = true := by
  have batch : batchOrders 302 = [remainingOrders[302]!, remainingOrders[303]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing302, signing303, True.intro⟩

end Jones.FourteenCrossing.Five3362
