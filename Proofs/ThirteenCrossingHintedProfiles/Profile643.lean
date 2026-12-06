import Proofs.ThirteenCrossingHintedProfiles.Profile643Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile643Batch27

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders643.all fun r => (signedPackedCandidates4WithSlots r (hints643 r)).all
      finish643) = true := by
  simp only [orders643, rows643, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows643_0_covered, rows643_1_covered, rows643_2_covered, rows643_3_covered,
    rows643_4_covered, rows643_5_covered, rows643_6_covered, rows643_7_covered,
    rows643_8_covered, rows643_9_covered, rows643_10_covered, rows643_11_covered,
    rows643_12_covered, rows643_13_covered, rows643_14_covered, rows643_15_covered,
    rows643_16_covered, rows643_17_covered, rows643_18_covered, rows643_19_covered,
    rows643_20_covered, rows643_21_covered, rows643_22_covered, rows643_23_covered,
    rows643_24_covered, rows643_25_covered, rows643_26_covered, rows643_27_covered, Bool.and_self]

theorem cover643 : OrdersCoveredWithHints 3 (ordersFor 3 [6, 4, 3]) hints643 := by
  rw [orders643_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish643_sound

end Jones.ThirteenCrossing.HintedProfiles
