import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch9First
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch9Last

namespace Jones.ThirteenCrossing.HintedProfiles

theorem rows33223_9_covered :
    ((rows33223_9.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (hints33223 r)).all finish33223) = true := by
  have split : rows33223_9 = rows33223_9.take 1 ++ rows33223_9.drop 1 := (List.take_append_drop 1 _).symm
  conv => lhs; rw [split]
  simp only [List.map_append, List.all_append, rows33223_9_first_covered, rows33223_9_last_covered, Bool.and_self]

end Jones.ThirteenCrossing.HintedProfiles
