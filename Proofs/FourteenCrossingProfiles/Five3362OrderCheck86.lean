import Proofs.FourteenCrossingProfiles.Five3362Signing86
import Proofs.FourteenCrossingProfiles.Five3362Signing87

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects86 : (batchOrders 86).all rejects = true := by
  have batch : batchOrders 86 = [remainingOrders[86]!, remainingOrders[87]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing86, signing87, True.intro⟩

end Jones.FourteenCrossing.Five3362
