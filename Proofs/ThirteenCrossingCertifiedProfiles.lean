import Proofs.ThirteenCrossingProfile823
import Proofs.ThirteenCrossingProfile832
import Proofs.ThirteenCrossingProfile922

/-! The completed thirteen-crossing profiles and the remaining detection statement. -/

namespace Jones.ThirteenCrossing

def certifiedProfiles (n : Nat) : List (List Nat) :=
  if n = 3 then [[9,2,2],[8,2,3],[8,3,2]] else []

theorem certifiedProfiles_covered (n : Nat) (p : List Nat) (member : p ∈ certifiedProfiles n) :
    OrdersCovered n (ordersFor n p) := by
  by_cases width : n = 3
  · subst n
    simp only [certifiedProfiles,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact cover922
    · exact cover823
    · exact cover832
  · simp [certifiedProfiles,width] at member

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
