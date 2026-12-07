import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch19First
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch19Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows32332_19_covered :
    ((rows32332_19.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints32332 r)).all finish32332) = true := by
  have split : rows32332_19 = rows32332_19.take 1 ++ rows32332_19.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows32332_19_first_covered, rows32332_19_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
