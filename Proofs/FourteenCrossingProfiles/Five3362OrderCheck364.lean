import Proofs.FourteenCrossingProfiles.Five3362Signing364
import Proofs.FourteenCrossingProfiles.Five3362Signing365

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects364 : (batchOrders 364).all rejects = true := by
  have batch : batchOrders 364 = [remainingOrders[364]!, remainingOrders[365]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing364, signing365, True.intro⟩

end Jones.FourteenCrossing.Five3362
