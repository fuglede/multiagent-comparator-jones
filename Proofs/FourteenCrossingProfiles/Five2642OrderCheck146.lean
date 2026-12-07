import Proofs.FourteenCrossingProfiles.Five2642Signing146
import Proofs.FourteenCrossingProfiles.Five2642Signing147

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects146 : (batchOrders 146).all rejects = true := by
  have batch : batchOrders 146 = [remainingOrders[146]!, remainingOrders[147]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing146, signing147, True.intro⟩

end Jones.FourteenCrossing.Five2642
