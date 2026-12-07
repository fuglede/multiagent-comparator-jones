import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch36First
import Proofs.ThirteenCrossingHintedProfiles.Profile373Batch36Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows373_36_covered :
    ((rows373_36.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints373 r)).all finish373) = true := by
  have split : rows373_36 = rows373_36.take 2 ++ rows373_36.drop 2 := (List.take_append_drop 2 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows373_36_first_covered, rows373_36_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
