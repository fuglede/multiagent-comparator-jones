import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch14First
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch14Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows23332_14_covered :
    ((rows23332_14.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints23332 r)).all finish23332) = true := by
  have split : rows23332_14 = rows23332_14.take 1 ++ rows23332_14.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows23332_14_first_covered, rows23332_14_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
