import Proofs.FourteenCrossingProfiles.Five2642Signing144
import Proofs.FourteenCrossingProfiles.Five2642Signing145

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects144 : (batchOrders 144).all rejects = true := by
  have batch : batchOrders 144 = [remainingOrders[144]!, remainingOrders[145]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing144, signing145, True.intro⟩

end Jones.FourteenCrossing.Five2642
