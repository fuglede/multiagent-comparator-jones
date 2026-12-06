import Proofs.ThirteenCrossingHintedProfiles.Profile22342Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch28
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch29
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch30
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch31

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders22342.all fun r => (signedPackedCandidates6WithSlots r (hints22342 r)).all
      finish22342) = true := by
  simp only [orders22342, rows22342, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows22342_0_covered, rows22342_1_covered, rows22342_2_covered, rows22342_3_covered,
    rows22342_4_covered, rows22342_5_covered, rows22342_6_covered, rows22342_7_covered,
    rows22342_8_covered, rows22342_9_covered, rows22342_10_covered, rows22342_11_covered,
    rows22342_12_covered, rows22342_13_covered, rows22342_14_covered, rows22342_15_covered,
    rows22342_16_covered, rows22342_17_covered, rows22342_18_covered, rows22342_19_covered,
    rows22342_20_covered, rows22342_21_covered, rows22342_22_covered, rows22342_23_covered,
    rows22342_24_covered, rows22342_25_covered, rows22342_26_covered, rows22342_27_covered,
    rows22342_28_covered, rows22342_29_covered, rows22342_30_covered, rows22342_31_covered, Bool.and_self]

theorem cover22342 : OrdersCoveredWithHints 5 (ordersFor 5 [2, 2, 3, 4, 2]) hints22342 := by
  rw [orders22342_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish22342_sound

end Jones.ThirteenCrossing.HintedProfiles
