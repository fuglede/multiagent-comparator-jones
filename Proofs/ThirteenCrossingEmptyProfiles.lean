import Proofs.ThirteenCrossingEmptyProfiles.FourStrand
import Proofs.ThirteenCrossingEmptyProfiles.Profile274First
import Proofs.ThirteenCrossingEmptyProfiles.Profile274Last
import Proofs.ThirteenCrossingEmptyProfiles.Profile22243
import Proofs.ThirteenCrossingEmptyProfiles.SixStrand

/-! Profiles whose pruned unsigned covers are empty. -/

namespace Jones.ThirteenCrossing

namespace EmptyProfiles

theorem empty274 : ordersFor 3 [2,7,4] = [] := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  change ordersFromReflectedLastSeeds 3 [2,7,4] (maximalRunSeeds [2,7,4] 2) = []
  simp only [seeds274, ordersFromReflectedLastSeeds_append, empty274First, empty274Last, List.nil_append]

end EmptyProfiles

def emptyProfiles (n : Nat) : List (List Nat) :=
  if n = 3 then [[3,4,6],[2,7,4],[2,6,5]]
  else if n = 5 then [[2,3,2,3,3],[2,2,3,3,3],[2,2,2,4,3]]
  else []

open EmptyProfiles in
theorem ordersFor_eq_nil_of_emptyProfile (n : Nat) (p : List Nat) (member : p ∈ emptyProfiles n) :
    ordersFor n p = [] := by
  by_cases narrow : n = 3
  · subst n
    simp only [emptyProfiles, ite_true, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact empty346
    · exact empty274
    · exact empty265
  · by_cases wider : n = 5
    · subst n
      simp only [emptyProfiles, narrow, ite_false, ite_true, List.mem_cons, List.mem_nil_iff,
        or_false] at member
      rcases member with rfl | rfl | rfl
      · exact empty23233
      · exact empty22333
      · exact empty22243
    · simp [emptyProfiles,narrow,wider] at member

end Jones.ThirteenCrossing
