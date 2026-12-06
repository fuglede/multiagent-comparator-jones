import Proofs.FourteenCrossingProfiles.Five3362Signing208
import Proofs.FourteenCrossingProfiles.Five3362Signing209

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects208 : (batchOrders 208).all rejects = true := by
  have batch : batchOrders 208 = [remainingOrders[208]!, remainingOrders[209]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing208, signing209, True.intro⟩

end Jones.FourteenCrossing.Five3362
