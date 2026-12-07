import Proofs.ThirteenCrossingHintedProfiles.Profile562Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch28
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch29
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch30
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch31
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch32
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch33
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch34
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch35
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch36
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch37
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch38
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch39
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch40
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch41
import Proofs.ThirteenCrossingHintedProfiles.Profile562Batch42

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
private theorem candidates_checked :
    (orders562.all fun r => (signedPackedCandidates4WithSlots r (hints562 r)).all
      finish562) = true := by
  simp only [orders562, rows562, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows562_0_covered, rows562_1_covered, rows562_2_covered, rows562_3_covered,
    rows562_4_covered, rows562_5_covered, rows562_6_covered, rows562_7_covered,
    rows562_8_covered, rows562_9_covered, rows562_10_covered, rows562_11_covered,
    rows562_12_covered, rows562_13_covered, rows562_14_covered, rows562_15_covered,
    rows562_16_covered, rows562_17_covered, rows562_18_covered, rows562_19_covered,
    rows562_20_covered, rows562_21_covered, rows562_22_covered, rows562_23_covered,
    rows562_24_covered, rows562_25_covered, rows562_26_covered, rows562_27_covered,
    rows562_28_covered, rows562_29_covered, rows562_30_covered, rows562_31_covered,
    rows562_32_covered, rows562_33_covered, rows562_34_covered, rows562_35_covered,
    rows562_36_covered, rows562_37_covered, rows562_38_covered, rows562_39_covered,
    rows562_40_covered, rows562_41_covered, rows562_42_covered, Bool.and_self]

theorem cover562 : OrdersCoveredWithHints 3 (ordersFor 3 [5, 6, 2]) hints562 := by
  rw [orders562_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish562_sound

end Jones.ThirteenCrossing.HintedProfiles
