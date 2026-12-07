import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch10First
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch10Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows23332_10_covered :
    ((rows23332_10.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints23332 r)).all finish23332) = true := by
  have split : rows23332_10 = rows23332_10.take 1 ++ rows23332_10.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows23332_10_first_covered, rows23332_10_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
