import Proofs.ThirteenCrossingHintedProfiles.Profile364Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile364Batch18

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders364.all fun r => (signedPackedCandidates4WithSlots r (hints364 r)).all
      finish364) = true := by
  simp only [orders364, rows364, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows364_0_covered, rows364_1_covered, rows364_2_covered, rows364_3_covered,
    rows364_4_covered, rows364_5_covered, rows364_6_covered, rows364_7_covered,
    rows364_8_covered, rows364_9_covered, rows364_10_covered, rows364_11_covered,
    rows364_12_covered, rows364_13_covered, rows364_14_covered, rows364_15_covered,
    rows364_16_covered, rows364_17_covered, rows364_18_covered, Bool.and_self]

theorem cover364 : OrdersCoveredWithHints 3 (ordersFor 3 [3, 6, 4]) hints364 := by
  rw [orders364_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish364_sound

end Jones.ThirteenCrossing.HintedProfiles
