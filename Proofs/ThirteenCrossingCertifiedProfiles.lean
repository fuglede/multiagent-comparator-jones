import Proofs.ThirteenCrossingEmptyProfiles
import Proofs.ThirteenCrossingProfile823
import Proofs.ThirteenCrossingProfile832
import Proofs.ThirteenCrossingProfile922
import Proofs.ThirteenCrossingProfile22522
import Proofs.ThirteenCrossingProfile32224
import Proofs.ThirteenCrossingProfile52222
import Proofs.ThirteenCrossingHintedProfiles.Profile22252
import Proofs.ThirteenCrossingHintedProfiles.Profile23242
import Proofs.ThirteenCrossingHintedProfiles.Profile25222
import Proofs.ThirteenCrossingHintedProfiles.Profile283
import Proofs.ThirteenCrossingHintedProfiles.Profile292
import Proofs.ThirteenCrossingHintedProfiles.Profile355
import Proofs.ThirteenCrossingHintedProfiles.Profile42322
import Proofs.ThirteenCrossingHintedProfiles.Profile436
import Proofs.ThirteenCrossingHintedProfiles.Profile43222
import Proofs.ThirteenCrossingHintedProfiles.Profile445
import Proofs.ThirteenCrossingHintedProfiles.Profile526
import Proofs.ThirteenCrossingHintedProfiles.Profile535
import Proofs.ThirteenCrossingHintedProfiles.Profile625
import Proofs.ThirteenCrossingHintedProfiles.Profile634
import Proofs.ThirteenCrossingHintedProfiles.Profile652
import Proofs.ThirteenCrossingHintedProfiles.Profile724
import Proofs.ThirteenCrossingHintedProfiles.Profile733
import Proofs.ThirteenCrossingHintedProfiles.Profile742

/-! The completed thirteen-crossing profiles and the remaining detection statement. -/

namespace Jones.ThirteenCrossing

def reflectionExcludedProfiles (n : Nat) : List (List Nat) :=
  (TwelveCrossing.multiplicityProfiles n (13-2*n)).filter fun p => !reflectionProfilePass n p

def certifiedProfiles (n : Nat) : List (List Nat) :=
  (if n = 3 then [[9,2,2],[8,2,3],[8,3,2]]
    else if n = 5 then [[3,2,2,2,4],[5,2,2,2,2],[2,2,5,2,2]] else []) ++
  (reflectionExcludedProfiles n ++ emptyProfiles n)

theorem certifiedProfiles_covered (n : Nat) (p : List Nat) (member : p ∈ certifiedProfiles n) :
    OrdersCovered n (ordersFor n p) := by
  rcases List.mem_append.mp member with checked | excluded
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
  · have empty : ordersFor n p = [] := by
      rcases List.mem_append.mp excluded with reflected | checkedEmpty
      · have rejected := (List.mem_filter.mp reflected).2
        rw [Bool.not_eq_true'] at rejected
        exact ordersFor_eq_nil_of_reflectionProfile n p rejected
      · exact ordersFor_eq_nil_of_emptyProfile n p checkedEmpty
    rw [empty]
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

/-- Profiles checked with lowering hints, together with the existing cover. -/
def certifiedHintedProfiles (n : Nat) : List (List Nat) :=
  (if n = 3 then [[2,8,3],[2,9,2],[3,5,5],[4,3,6],[4,4,5],[5,2,6],
    [5,3,5],[6,2,5],[6,3,4],[6,5,2],[7,2,4],[7,3,3],[7,4,2]]
    else if n = 5 then [[2,2,2,5,2],[2,3,2,4,2],[2,5,2,2,2],[4,2,3,2,2],[4,3,2,2,2]] else []) ++
  certifiedProfiles n

open HintedProfiles in
def certifiedHintsFor (n : Nat) (p : List Nat) : List Nat → List AdjacentProjection.LoweringHint :=
  if n = 5 ∧ p = [4,2,3,2,2] then hints42322
  else if n = 5 ∧ p = [4,3,2,2,2] then hints43222
  else profileLoweringHints n

open HintedProfiles AdjacentProjection in
theorem certifiedHintsFor_checked (n : Nat) (p r : List Nat) :
    (certifiedHintsFor n p r).all (checkLoweringHint (decodeIndices n r)) = true := by
  unfold certifiedHintsFor
  split
  · rename_i selected
    rw [selected.1]
    exact hints42322_checked r
  · split
    · rename_i selected
      rw [selected.1]
      exact hints43222_checked r
    · exact profileLoweringHints_checked n r

open HintedProfiles in
theorem certifiedHintedProfiles_covered (n : Nat) (p : List Nat)
    (member : p ∈ certifiedHintedProfiles n) :
    OrdersCoveredWithHints n (ordersFor n p) (certifiedHintsFor n p) := by
  rcases List.mem_append.mp member with checked | existing
  · by_cases width : n = 3
    · subst n
      have hints : certifiedHintsFor 3 p = profileLoweringHints 3 := by simp [certifiedHintsFor]
      rw [hints]
      simp only [ite_true, List.mem_cons, List.mem_nil_iff, or_false] at checked
      rcases checked with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cover283
      · exact cover292
      · exact cover355
      · exact cover436
      · exact cover445
      · exact cover526
      · exact cover535
      · exact cover625
      · exact cover634
      · exact cover652
      · exact cover724
      · exact cover733
      · exact cover742
    · by_cases wider : n = 5
      · subst n
        simp only [width, ite_false, ite_true, List.mem_cons, List.mem_nil_iff, or_false] at checked
        rcases checked with rfl | rfl | rfl | rfl | rfl
        · exact cover22252
        · exact cover23242
        · exact cover25222
        · exact cover42322
        · exact cover43222
      · simp [width,wider] at checked
  · exact (certifiedProfiles_covered n p existing).withHints _

open HintedProfiles in
private theorem certifiedHintsFor_eq_of_remaining {n : Nat} {p : List Nat}
    (remaining : p ∉ certifiedHintedProfiles n) : certifiedHintsFor n p = profileLoweringHints n := by
  unfold certifiedHintsFor
  split
  · rename_i selected
    obtain ⟨rfl,rfl⟩ := selected
    exact (remaining (by decide)).elim
  · split
    · rename_i selected
      obtain ⟨rfl,rfl⟩ := selected
      exact (remaining (by decide)).elim
    · rfl

open HintedProfiles in
/-- Generate and apply sound lowering hints for every remaining unsigned order. -/
theorem reduce_thirteen_with_computed_hints
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n), p ∉ certifiedHintedProfiles n ∧
        ∃ r ∈ ordersFor n p,
          ∃ w ∈ signedCandidates n r (profileLoweringHints n r), IsKnot ⟨n,w⟩ ∧
            jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_thirteen_to_uncovered_profiles_withProfileHints certifiedHintedProfiles certifiedHintsFor
      (fun n _ p _ r _ => certifiedHintsFor_checked n p r) certifiedHintedProfiles_covered
      b length knot unit with done | ⟨n,width,p,profile,remaining,r,listed,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · rw [certifiedHintsFor_eq_of_remaining remaining] at eligible
    exact .inr ⟨n,width,p,profile,remaining,r,listed,w,eligible,wKnot,wUnit,equiv⟩

end Jones.ThirteenCrossing
