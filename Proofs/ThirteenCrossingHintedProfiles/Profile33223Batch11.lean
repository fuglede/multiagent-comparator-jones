import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch11First
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch11Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows33223_11_covered :
    ((rows33223_11.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints33223 r)).all finish33223) = true := by
  have split : rows33223_11 = rows33223_11.take 1 ++ rows33223_11.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows33223_11_first_covered, rows33223_11_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
