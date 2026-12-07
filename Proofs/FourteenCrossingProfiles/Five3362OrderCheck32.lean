import Proofs.FourteenCrossingProfiles.Five3362Signing32
import Proofs.FourteenCrossingProfiles.Five3362Signing33

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects32 : (batchOrders 32).all rejects = true := by
  have batch : batchOrders 32 = [remainingOrders[32]!, remainingOrders[33]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing32, signing33, True.intro⟩

end Jones.FourteenCrossing.Five3362
