import Proofs.FourteenCrossingProfiles.Five2642Signing180
import Proofs.FourteenCrossingProfiles.Five2642Signing181

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects180 : (batchOrders 180).all rejects = true := by
  have batch : batchOrders 180 = [remainingOrders[180]!, remainingOrders[181]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing180, signing181, True.intro⟩

end Jones.FourteenCrossing.Five2642
