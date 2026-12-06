import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch1First
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch1Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows23332_1_covered :
    ((rows23332_1.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints23332 r)).all finish23332) = true := by
  have split : rows23332_1 = rows23332_1.take 1 ++ rows23332_1.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows23332_1_first_covered, rows23332_1_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
