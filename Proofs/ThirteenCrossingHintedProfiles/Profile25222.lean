import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile25222Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile25222Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile25222Batch2

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem orders_exact : ordersFor 5 [2,5,2,2,2] = orders25222 := by
  rw [ordersFor_eq_reflectedLastSeeds 5 (by decide) _]
  decide +kernel

private theorem candidates_checked :
    (orders25222.all fun r => (signedPackedCandidates6WithSlots r (profileLoweringHints 5 r)).all
      (fun _ => false)) = true := by
  simp only [orders25222, rows25222, List.map_append, List.all_append, rows25222_0_covered,
    rows25222_1_covered, rows25222_2_covered, Bool.and_self]

theorem cover25222 : OrdersCoveredWithHints 5 (ordersFor 5 [2,5,2,2,2]) (profileLoweringHints 5) := by
  rw [orders_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked (by simp)

end Jones.ThirteenCrossing.HintedProfiles
