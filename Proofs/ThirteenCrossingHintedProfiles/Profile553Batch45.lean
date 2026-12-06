import Proofs.ThirteenCrossingHintedProfiles.Profile553Batch45First
import Proofs.ThirteenCrossingHintedProfiles.Profile553Batch45Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows553_45_covered :
    ((rows553_45.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints553 r)).all finish553) = true := by
  have split : rows553_45 = rows553_45.take 2 ++ rows553_45.drop 2 := (List.take_append_drop 2 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows553_45_first_covered, rows553_45_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
