import Proofs.FourteenCrossingProfiles.Five3362Signing258
import Proofs.FourteenCrossingProfiles.Five3362Signing259

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects258 : (batchOrders 258).all rejects = true := by
  have batch : batchOrders 258 = [remainingOrders[258]!, remainingOrders[259]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing258, signing259, True.intro⟩

end Jones.FourteenCrossing.Five3362
