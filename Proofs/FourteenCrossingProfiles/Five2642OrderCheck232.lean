import Proofs.FourteenCrossingProfiles.Five2642Signing232
import Proofs.FourteenCrossingProfiles.Five2642Signing233

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects232 : (batchOrders 232).all rejects = true := by
  have batch : batchOrders 232 = [remainingOrders[232]!, remainingOrders[233]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing232, signing233, True.intro⟩

end Jones.FourteenCrossing.Five2642
