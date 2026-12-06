import Proofs.ThirteenCrossingHintedProfiles.Profile33232Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch28
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch29
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch30
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch31
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch32
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch33
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch34
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch35
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch36
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch37
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch38
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch39
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch40
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch41
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch42
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch43
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch44
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch45
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch46
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch47
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch48
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch49
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch50
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch51
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch52
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch53
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch54
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch55
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch56
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch57
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch58
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch59
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch60
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch61
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch62
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch63
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch64
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch65
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch66
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch67
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch68
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Batch69

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders33232.all fun r =>
      (signedPackedCandidates6WithSlots r (hints33232 r)).all (check33232 r)) = true := by
  simp only [orders33232, rows33232, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows33232_0_covered, rows33232_1_covered, rows33232_2_covered, rows33232_3_covered,
    rows33232_4_covered, rows33232_5_covered, rows33232_6_covered, rows33232_7_covered,
    rows33232_8_covered, rows33232_9_covered, rows33232_10_covered, rows33232_11_covered,
    rows33232_12_covered, rows33232_13_covered, rows33232_14_covered, rows33232_15_covered,
    rows33232_16_covered, rows33232_17_covered, rows33232_18_covered, rows33232_19_covered,
    rows33232_20_covered, rows33232_21_covered, rows33232_22_covered, rows33232_23_covered,
    rows33232_24_covered, rows33232_25_covered, rows33232_26_covered, rows33232_27_covered,
    rows33232_28_covered, rows33232_29_covered, rows33232_30_covered, rows33232_31_covered,
    rows33232_32_covered, rows33232_33_covered, rows33232_34_covered, rows33232_35_covered,
    rows33232_36_covered, rows33232_37_covered, rows33232_38_covered, rows33232_39_covered,
    rows33232_40_covered, rows33232_41_covered, rows33232_42_covered, rows33232_43_covered,
    rows33232_44_covered, rows33232_45_covered, rows33232_46_covered, rows33232_47_covered,
    rows33232_48_covered, rows33232_49_covered, rows33232_50_covered, rows33232_51_covered,
    rows33232_52_covered, rows33232_53_covered, rows33232_54_covered, rows33232_55_covered,
    rows33232_56_covered, rows33232_57_covered, rows33232_58_covered, rows33232_59_covered,
    rows33232_60_covered, rows33232_61_covered, rows33232_62_covered, rows33232_63_covered,
    rows33232_64_covered, rows33232_65_covered, rows33232_66_covered, rows33232_67_covered,
    rows33232_68_covered, rows33232_69_covered, Bool.and_self]

theorem detect_or_pending33232 (r : List Nat) (listed : r ∈ ordersFor 5 [3, 3, 2, 3, 2])
    (w : BraidWord 5) (eligible : w ∈ signedCandidates 5 r (hints33232 r))
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) :
    IsUnknot ⟨5,w⟩ ∨ w ∈ pending33232 := by
  rw [orders33232_exact] at listed
  have signed := mem_signedPackedCandidates6WithSlots_of_mem eligible
  exact check33232_sound r w (List.all_eq_true.mp (List.all_eq_true.mp candidates_checked r listed) w signed)
    knot unit

end Jones.ThirteenCrossing.HintedProfiles
