import Proofs.ThirteenCrossingHintedProfiles.Profile24322Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch28
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch29
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch30
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch31
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch32
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Batch33

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders24322.all fun r => (signedPackedCandidates6WithSlots r (hints24322 r)).all
      finish24322) = true := by
  simp only [orders24322, rows24322, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows24322_0_covered, rows24322_1_covered, rows24322_2_covered, rows24322_3_covered,
    rows24322_4_covered, rows24322_5_covered, rows24322_6_covered, rows24322_7_covered,
    rows24322_8_covered, rows24322_9_covered, rows24322_10_covered, rows24322_11_covered,
    rows24322_12_covered, rows24322_13_covered, rows24322_14_covered, rows24322_15_covered,
    rows24322_16_covered, rows24322_17_covered, rows24322_18_covered, rows24322_19_covered,
    rows24322_20_covered, rows24322_21_covered, rows24322_22_covered, rows24322_23_covered,
    rows24322_24_covered, rows24322_25_covered, rows24322_26_covered, rows24322_27_covered,
    rows24322_28_covered, rows24322_29_covered, rows24322_30_covered, rows24322_31_covered,
    rows24322_32_covered, rows24322_33_covered, Bool.and_self]

theorem cover24322 : OrdersCoveredWithHints 5 (ordersFor 5 [2, 4, 3, 2, 2]) hints24322 := by
  rw [orders24322_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish24322_sound

end Jones.ThirteenCrossing.HintedProfiles
