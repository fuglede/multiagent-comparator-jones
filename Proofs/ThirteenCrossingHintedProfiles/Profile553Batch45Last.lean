import Proofs.ThirteenCrossingHintedProfiles.Profile553Batch45Middle
import Proofs.ThirteenCrossingHintedProfiles.Profile553Batch45End

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows553_45_last_covered :
    (((rows553_45.drop 2).map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints553 r)).all finish553) = true := by
  have split : rows553_45.drop 2 = ((rows553_45.drop 2).take 1) ++ (rows553_45.drop 2).drop 1 :=
    (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows553_45_middle_covered, rows553_45_end_covered,
    Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
