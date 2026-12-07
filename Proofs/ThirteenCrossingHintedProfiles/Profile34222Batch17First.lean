import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch17FirstBefore
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Batch17FirstAfter

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows34222_17_first_covered :
    (((rows34222_17.take 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints34222 r)).all finish34222) = true := by
  let r := (rows34222_17.map Prod.fst)[0]!
  change ((signedPackedCandidates6WithSlots r (hints34222 r)).all finish34222 && true) = true
  rw [Bool.and_true]
  exact signedPackedCandidates6WithSlots_all_of_parts r (hints34222 r) 64 finish34222
    rows34222_17_first_covered_before rows34222_17_first_covered_after

end Jones.ThirteenCrossing.HintedProfiles
