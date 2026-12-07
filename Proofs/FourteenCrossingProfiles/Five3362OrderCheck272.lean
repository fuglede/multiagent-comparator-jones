import Proofs.FourteenCrossingProfiles.Five3362Signing272
import Proofs.FourteenCrossingProfiles.Five3362Signing273

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects272 : (batchOrders 272).all rejects = true := by
  have batch : batchOrders 272 = [remainingOrders[272]!, remainingOrders[273]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing272, signing273, True.intro⟩

end Jones.FourteenCrossing.Five3362
