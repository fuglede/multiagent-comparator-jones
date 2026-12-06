import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch12First
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch12Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows34222_12_covered :
    ((rows34222_12.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints34222 r)).all finish34222) = true := by
  have split : rows34222_12 = rows34222_12.take 1 ++ rows34222_12.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows34222_12_first_covered, rows34222_12_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
