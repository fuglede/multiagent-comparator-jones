import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch14First
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch14Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows32233_14_covered :
    ((rows32233_14.map Prod.fst).all fun r =>
      (remainingSignedPackedCandidates6 r (hints32233 r) (finish32233 r)).isEmpty) = true := by
  have split : rows32233_14 = rows32233_14.take 1 ++ rows32233_14.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows32233_14_first_covered, rows32233_14_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
