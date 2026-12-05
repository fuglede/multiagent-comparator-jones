import Proofs.ThirteenCrossingProfile823
import Proofs.ThirteenCrossingProfile832
import Proofs.ThirteenCrossingProfile922
import Proofs.ThirteenCrossingProfile22522
import Proofs.ThirteenCrossingProfile32224
import Proofs.ThirteenCrossingProfile52222

/-! The completed thirteen-crossing profiles and the remaining detection statement. -/

namespace Jones.ThirteenCrossing

def reflectionExcludedProfiles (n : Nat) : List (List Nat) :=
  (TwelveCrossing.multiplicityProfiles n (13-2*n)).filter fun p => !reflectionProfilePass n p

def certifiedProfiles (n : Nat) : List (List Nat) :=
  (if n = 3 then [[9,2,2],[8,2,3],[8,3,2]]
    else if n = 5 then [[3,2,2,2,4],[5,2,2,2,2],[2,2,5,2,2]] else []) ++ reflectionExcludedProfiles n

theorem certifiedProfiles_covered (n : Nat) (p : List Nat) (member : p ∈ certifiedProfiles n) :
    OrdersCovered n (ordersFor n p) := by
  rcases List.mem_append.mp member with checked | reflected
  · by_cases width : n = 3
    · subst n
      simp only [ite_true,List.mem_cons,List.mem_nil_iff,or_false] at checked
      rcases checked with rfl | rfl | rfl
      · exact cover922
      · exact cover823
      · exact cover832
    · by_cases wider : n = 5
      · subst n
        simp only [width,ite_false,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at checked
        rcases checked with rfl | rfl | rfl
        · exact cover32224
        · exact cover52222
        · exact cover22522
      · simp [width,wider] at checked
  · have rejected := (List.mem_filter.mp reflected).2
    rw [Bool.not_eq_true'] at rejected
    rw [ordersFor_eq_nil_of_reflectionProfile n p rejected]
    intro r listed
    exact (List.not_mem_nil listed).elim

/-- A remaining thirteen-crossing case must come from an uncertified profile. -/
theorem reduce_thirteen_to_remaining_profiles
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n), p ∉ certifiedProfiles n ∧
        ∃ r ∈ ordersFor n p, ∃ w ∈ signedCandidates n r [], IsKnot ⟨n,w⟩ ∧
          jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  exact reduce_thirteen_to_uncovered_profiles certifiedProfiles certifiedProfiles_covered b length knot unit

end Jones.ThirteenCrossing
