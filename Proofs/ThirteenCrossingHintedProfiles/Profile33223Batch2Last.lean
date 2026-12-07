import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch2LastBefore
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch2LastAfter

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows33223_2_last_covered :
    (((rows33223_2.drop 1).map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints33223 r)).all finish33223) = true := by
  let r := (rows33223_2.map Prod.fst)[1]!
  change ((signedPackedCandidates6WithSlots r (hints33223 r)).all finish33223 && true) = true
  rw [Bool.and_true]
  exact signedPackedCandidates6WithSlots_all_of_parts r (hints33223 r) 128 finish33223
    rows33223_2_last_covered_before rows33223_2_last_covered_after

end Jones.ThirteenCrossing.HintedProfiles
