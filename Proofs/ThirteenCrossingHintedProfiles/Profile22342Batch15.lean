import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch15First
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch15Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows22342_15_covered :
    ((rows22342_15.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints22342 r)).all finish22342) = true := by
  have split : rows22342_15 = rows22342_15.take 1 ++ rows22342_15.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows22342_15_first_covered, rows22342_15_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
