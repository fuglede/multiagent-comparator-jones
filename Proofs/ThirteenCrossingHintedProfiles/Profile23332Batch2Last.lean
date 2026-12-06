import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch2LastBefore
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch2LastAfter

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows23332_2_last_covered :
    (((rows23332_2.drop 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints23332 r)).all finish23332) = true := by
  let r := (rows23332_2.map Prod.fst)[1]!
  change ((signedPackedCandidates6WithSlots r (hints23332 r)).all finish23332 && true) = true
  rw [Bool.and_true]
  exact signedPackedCandidates6WithSlots_all_of_parts r (hints23332 r) 256 finish23332
    rows23332_2_last_covered_before rows23332_2_last_covered_after

end Jones.ThirteenCrossing.HintedProfiles
