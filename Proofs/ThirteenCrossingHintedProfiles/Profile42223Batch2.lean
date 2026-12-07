import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch2First
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch2Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows42223_2_covered :
    ((rows42223_2.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints42223 r)).all finish42223) = true := by
  have split : rows42223_2 = rows42223_2.take 1 ++ rows42223_2.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows42223_2_first_covered, rows42223_2_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
