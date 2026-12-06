import Proofs.KhovanovLowerCongruenceCertificate

/-! Decide the rational canonical filtration by exact elimination on the saturated lower system. -/

namespace Jones.Khovanov.RationalBarNatan

open TwoPowerCongruence

/-- The numerators and denominator of a rational lift, or a separating functional
on the rows of the saturated lower system. -/
def solveCanonicalLowerRational (b : Braid) (cutoff : Int) :
    let system := canonicalLowerSaturatedSystem b cutoff
    RationalCertificate system.rowCount system.columnCount :=
  let system := canonicalLowerSaturatedSystem b cutoff
  solveRational system.rowCount system.columnCount system.matrix system.target

theorem solveCanonicalLowerRational_valid (b : Braid) (cutoff : Int) :
    let system := canonicalLowerSaturatedSystem b cutoff
    RationalValid (List.finRange system.rowCount) system.matrix system.target
      (solveCanonicalLowerRational b cutoff) := by
  dsimp only [solveCanonicalLowerRational]
  exact solveRational_valid ..

/-- Decide whether the saturated system admits a rational canonical lift. -/
def checkCanonicalClassAboveRational (b : Braid) (cutoff : Int) : Bool :=
  match solveCanonicalLowerRational b cutoff with
  | .inl _ => true
  | .inr _ => false

theorem checkCanonicalClassAboveRational_iff (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    checkCanonicalClassAboveRational b cutoff = true ↔ rationalCanonicalClassAbove b cutoff := by
  rw [rationalCanonicalClassAbove_iff_saturated_lower_solution b knot cutoff]
  have valid := solveCanonicalLowerRational_valid b cutoff
  unfold checkCanonicalClassAboveRational
  cases computed : solveCanonicalLowerRational b cutoff with
  | inl pair =>
    obtain ⟨m,x⟩ := pair
    rw [computed] at valid
    exact iff_of_true rfl ⟨m,x,valid.1,fun i => valid.2 i (List.mem_finRange i)⟩
  | inr w =>
    rw [computed] at valid
    exact iff_of_false (by simp) (CongruenceSystem.not_rationallySoluble_of_annihilator _ w valid.1 valid.2)

/-- Two consecutive cutoff tests certify the rational canonical level. -/
theorem rationalCanonicalLevel_eq_iff_checks (b : Braid) (knot : IsKnot b) (q : Int) :
    rationalCanonicalLevel b knot = q ↔
      checkCanonicalClassAboveRational b q = true ∧ checkCanonicalClassAboveRational b (q+1) = false := by
  rw [Bool.eq_false_iff,ne_eq,checkCanonicalClassAboveRational_iff b knot q,
    checkCanonicalClassAboveRational_iff b knot (q+1),rationalCanonicalClassAbove_iff b knot q,
    rationalCanonicalClassAbove_iff b knot (q+1)]
  omega

end Jones.Khovanov.RationalBarNatan
