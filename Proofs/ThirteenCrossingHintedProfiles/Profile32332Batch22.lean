import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch22First
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch22Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows32332_22_covered :
    ((rows32332_22.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints32332 r)).all finish32332) = true := by
  have split : rows32332_22 = rows32332_22.take 1 ++ rows32332_22.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows32332_22_first_covered, rows32332_22_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
