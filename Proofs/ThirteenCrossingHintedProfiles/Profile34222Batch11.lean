import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch11First
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch11Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows34222_11_covered :
    ((rows34222_11.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints34222 r)).all finish34222) = true := by
  have split : rows34222_11 = rows34222_11.take 1 ++ rows34222_11.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows34222_11_first_covered, rows34222_11_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
