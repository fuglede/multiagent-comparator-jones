import Proofs.ThirteenCrossingHintedProfiles.Profile22252Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Batch8

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders22252.all fun r => (signedPackedCandidates6WithSlots r (profileLoweringHints 5 r)).all
      finish22252) = true := by
  simp only [orders22252, rows22252, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows22252_0_covered, rows22252_1_covered, rows22252_2_covered, rows22252_3_covered,
    rows22252_4_covered, rows22252_5_covered, rows22252_6_covered, rows22252_7_covered,
    rows22252_8_covered, Bool.and_self]

theorem cover22252 : OrdersCoveredWithHints 5 (ordersFor 5 [2, 2, 2, 5, 2]) (profileLoweringHints 5) := by
  rw [orders22252_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish22252_sound

end Jones.ThirteenCrossing.HintedProfiles
