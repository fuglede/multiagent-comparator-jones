import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch3First
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch3Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows32323_3_covered :
    ((rows32323_3.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints32323 r)).all finish32323) = true := by
  have split : rows32323_3 = rows32323_3.take 1 ++ rows32323_3.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows32323_3_first_covered, rows32323_3_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
