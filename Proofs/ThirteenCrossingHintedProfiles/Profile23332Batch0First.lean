import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch0FirstBefore
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch0FirstAfter

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows23332_0_first_covered :
    (((rows23332_0.take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints23332 r)).all finish23332) = true := by
  let r := (rows23332_0.map Prod.fst)[0]!
  change ((signedPackedCandidates6WithSlots r (hints23332 r)).all finish23332 && true) = true
  rw [Bool.and_true]
  exact signedPackedCandidates6WithSlots_all_of_parts r (hints23332 r) 256 finish23332
    rows23332_0_first_covered_before rows23332_0_first_covered_after

end Jones.ThirteenCrossing.HintedProfiles
