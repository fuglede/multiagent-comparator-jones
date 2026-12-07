import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch25First
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch25Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows32332_25_covered :
    ((rows32332_25.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints32332 r)).all finish32332) = true := by
  have split : rows32332_25 = rows32332_25.take 1 ++ rows32332_25.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows32332_25_first_covered, rows32332_25_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
