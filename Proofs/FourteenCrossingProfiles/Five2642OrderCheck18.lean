import Proofs.FourteenCrossingProfiles.Five2642Signing18
import Proofs.FourteenCrossingProfiles.Five2642Signing19

namespace Jones.FourteenCrossing.Five2642

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects18 : (batchOrders 18).all rejects = true := by
  have batch : batchOrders 18 = [remainingOrders[18]!, remainingOrders[19]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing18, signing19, True.intro⟩

end Jones.FourteenCrossing.Five2642
