import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch17First
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Batch17Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows22342_17_covered :
    ((rows22342_17.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints22342 r)).all finish22342) = true := by
  have split : rows22342_17 = rows22342_17.take 1 ++ rows22342_17.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows22342_17_first_covered, rows22342_17_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
