import Proofs.FourteenCrossingProfiles.Five2642Signing2
import Proofs.FourteenCrossingProfiles.Five2642Signing3

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects2 : (batchOrders 2).all rejects = true := by
  have batch : batchOrders 2 = [remainingOrders[2]!, remainingOrders[3]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing2, signing3, True.intro⟩

end Jones.FourteenCrossing.Five2642
