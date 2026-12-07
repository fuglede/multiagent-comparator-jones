import Proofs.FourteenCrossingProfiles.Five3362Signing304
import Proofs.FourteenCrossingProfiles.Five3362Signing305

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects304 : (batchOrders 304).all rejects = true := by
  have batch : batchOrders 304 = [remainingOrders[304]!, remainingOrders[305]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing304, signing305, True.intro⟩

end Jones.FourteenCrossing.Five3362
