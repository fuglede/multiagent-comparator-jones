import Proofs.FourteenCrossingProfiles.Five2642Signing156
import Proofs.FourteenCrossingProfiles.Five2642Signing157

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects156 : (batchOrders 156).all rejects = true := by
  have batch : batchOrders 156 = [remainingOrders[156]!, remainingOrders[157]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing156, signing157, True.intro⟩

end Jones.FourteenCrossing.Five2642
