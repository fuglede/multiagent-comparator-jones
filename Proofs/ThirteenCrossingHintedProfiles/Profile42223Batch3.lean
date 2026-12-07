import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch3First
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch3Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows42223_3_covered :
    ((rows42223_3.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints42223 r)).all finish42223) = true := by
  have split : rows42223_3 = rows42223_3.take 1 ++ rows42223_3.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows42223_3_first_covered, rows42223_3_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
