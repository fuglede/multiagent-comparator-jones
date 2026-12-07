import Proofs.ThirteenCrossingHintedProfiles.Profile34222Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch23

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders34222.all fun r => (signedPackedCandidates6WithSlots r (hints34222 r)).all
      finish34222) = true := by
  simp only [orders34222, rows34222, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows34222_0_covered, rows34222_1_covered, rows34222_2_covered, rows34222_3_covered,
    rows34222_4_covered, rows34222_5_covered, rows34222_6_covered, rows34222_7_covered,
    rows34222_8_covered, rows34222_9_covered, rows34222_10_covered, rows34222_11_covered,
    rows34222_12_covered, rows34222_13_covered, rows34222_14_covered, rows34222_15_covered,
    rows34222_16_covered, rows34222_17_covered, rows34222_18_covered, rows34222_19_covered,
    rows34222_20_covered, rows34222_21_covered, rows34222_22_covered, rows34222_23_covered, Bool.and_self]

theorem cover34222 : OrdersCoveredWithHints 5 (ordersFor 5 [3, 4, 2, 2, 2]) hints34222 := by
  rw [orders34222_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish34222_sound

end Jones.ThirteenCrossing.HintedProfiles
