import Proofs.ThirteenCrossingHintedProfiles.Profile373Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch28
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch29
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch30
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch31
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch32
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch33
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch34
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch35
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch36
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch37
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch38
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch39
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch40
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch41
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch42
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch43
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch44

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
private theorem candidates_checked :
    (orders373.all fun r => (signedPackedCandidates4WithSlots r (hints373 r)).all
      finish373) = true := by
  simp only [orders373, rows373, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows373_0_covered, rows373_1_covered, rows373_2_covered, rows373_3_covered,
    rows373_4_covered, rows373_5_covered, rows373_6_covered, rows373_7_covered,
    rows373_8_covered, rows373_9_covered, rows373_10_covered, rows373_11_covered,
    rows373_12_covered, rows373_13_covered, rows373_14_covered, rows373_15_covered,
    rows373_16_covered, rows373_17_covered, rows373_18_covered, rows373_19_covered,
    rows373_20_covered, rows373_21_covered, rows373_22_covered, rows373_23_covered,
    rows373_24_covered, rows373_25_covered, rows373_26_covered, rows373_27_covered,
    rows373_28_covered, rows373_29_covered, rows373_30_covered, rows373_31_covered,
    rows373_32_covered, rows373_33_covered, rows373_34_covered, rows373_35_covered,
    rows373_36_covered, rows373_37_covered, rows373_38_covered, rows373_39_covered,
    rows373_40_covered, rows373_41_covered, rows373_42_covered, rows373_43_covered,
    rows373_44_covered, Bool.and_self]

theorem cover373 : OrdersCoveredWithHints 3 (ordersFor 3 [3, 7, 3]) hints373 := by
  rw [orders373_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish373_sound

end Jones.ThirteenCrossing.HintedProfiles
