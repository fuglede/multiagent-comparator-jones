import Proofs.ThirteenCrossingHintedProfiles.Profile553Batch52First
import Proofs.ThirteenCrossingHintedProfiles.Profile553Batch52Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows553_52_covered :
    ((rows553_52.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints553 r)).all finish553) = true := by
  have split : rows553_52 = rows553_52.take 2 ++ rows553_52.drop 2 := (List.take_append_drop 2 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows553_52_first_covered, rows553_52_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
