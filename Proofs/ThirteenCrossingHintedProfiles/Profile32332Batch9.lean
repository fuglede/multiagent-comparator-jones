import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch9First
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch9Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows32332_9_covered :
    ((rows32332_9.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints32332 r)).all finish32332) = true := by
  have split : rows32332_9 = rows32332_9.take 1 ++ rows32332_9.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows32332_9_first_covered, rows32332_9_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
