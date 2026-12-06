import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch0First
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch0Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows42223_0_covered :
    ((rows42223_0.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints42223 r)).all finish42223) = true := by
  have split : rows42223_0 = rows42223_0.take 1 ++ rows42223_0.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows42223_0_first_covered, rows42223_0_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
