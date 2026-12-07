import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch17First
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch17Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows34222_17_covered :
    ((rows34222_17.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints34222 r)).all finish34222) = true := by
  have split : rows34222_17 = rows34222_17.take 1 ++ rows34222_17.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows34222_17_first_covered, rows34222_17_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
