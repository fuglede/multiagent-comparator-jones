import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch12FirstBefore
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch12FirstAfter

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows32332_12_first_covered :
    (((rows32332_12.take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints32332 r)).all finish32332) = true := by
  let r := (rows32332_12.map Prod.fst)[0]!
  change ((signedPackedCandidates6WithSlots r (hints32332 r)).all finish32332 && true) = true
  rw [Bool.and_true]
  exact signedPackedCandidates6WithSlots_all_of_parts r (hints32332 r) 64 finish32332
    rows32332_12_first_covered_before rows32332_12_first_covered_after

end Jones.ThirteenCrossing.HintedProfiles
