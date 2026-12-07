import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch16LastBefore
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch16LastAfter

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows34222_16_last_covered :
    (((rows34222_16.drop 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints34222 r)).all finish34222) = true := by
  let r := (rows34222_16.map Prod.fst)[1]!
  change ((signedPackedCandidates6WithSlots r (hints34222 r)).all finish34222 && true) = true
  rw [Bool.and_true]
  exact signedPackedCandidates6WithSlots_all_of_parts r (hints34222 r) 64 finish34222
    rows34222_16_last_covered_before rows34222_16_last_covered_after

end Jones.ThirteenCrossing.HintedProfiles
