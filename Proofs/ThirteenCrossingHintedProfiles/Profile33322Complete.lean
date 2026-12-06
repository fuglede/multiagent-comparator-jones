import Proofs.ThirteenCrossingHintedProfiles.Profile33322
import Proofs.ThirteenCrossingHintedProfiles.Profile33322FinalReplay0
import Proofs.ThirteenCrossingHintedProfiles.Profile33322FinalReplay1
import Proofs.ThirteenCrossingHintedProfiles.Profile33322FinalReplay2
import Proofs.ThirteenCrossingHintedProfiles.Profile33322FinalReplay3
import Proofs.ThirteenCrossingHintedProfiles.Profile33322FinalReplay4
import Proofs.ThirteenCrossingHintedProfiles.Profile33322FinalReplay5
import Proofs.ThirteenCrossingHintedProfiles.Profile33322FinalReplay6
import Proofs.ThirteenCrossingHintedProfiles.Profile33322FinalReplay7

namespace Jones.ThirteenCrossing.HintedProfiles

private def finalDirect33322 : ShorteningTable 5 :=
  final33322_0 ++ final33322_1 ++ final33322_2 ++ final33322_3

private theorem finalDirect33322_checked : checkDetectionReplayTable finalDirect33322 = true := by
  simp only [finalDirect33322, checkDetectionReplayTable_append, final33322_0_checked, final33322_1_checked, final33322_2_checked, final33322_3_checked, Bool.and_self]

private def finalReverse33322 : ShorteningTable 5 :=
  final33322_4 ++ final33322_5 ++ final33322_6 ++ final33322_7

private theorem finalReverse33322_checked : checkDetectionReplayTable finalReverse33322 = true := by
  simp only [finalReverse33322, checkDetectionReplayTable_append, final33322_4_checked, final33322_5_checked, final33322_6_checked, final33322_7_checked, Bool.and_self]

private def finishPending33322 (w : BraidWord 5) : Bool :=
  listedShortening finalDirect33322 w || listedShortening finalReverse33322 w.reverse

private theorem pending33322_checked : pending33322.all finishPending33322 = true := by
  decide +kernel

/-- All signed orders of this six-strand profile have checked reductions. -/
theorem cover33322 : OrdersCoveredWithHints 5 (ordersFor 5 [3,3,3,2,2]) hints33322 := by
  intro r order w eligible knot unit
  rcases detect_or_pending33322 r order w eligible knot unit with done | pending
  · exact done
  · have accepted := List.all_eq_true.mp pending33322_checked w pending
    rcases Bool.or_eq_true_iff.mp accepted with direct | reversed
    · exact listedDetectionReplay_sound finalDirect33322 finalDirect33322_checked w direct knot unit
    · exact listedReversedDetectionReplay_sound finalReverse33322 finalReverse33322_checked w reversed knot unit

end Jones.ThirteenCrossing.HintedProfiles
