import Proofs.FourteenCrossingProfiles.Five3362Signing106
import Proofs.FourteenCrossingProfiles.Five3362Signing107

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects106 : (batchOrders 106).all rejects = true := by
  have batch : batchOrders 106 = [remainingOrders[106]!, remainingOrders[107]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing106, signing107, True.intro⟩

end Jones.FourteenCrossing.Five3362
