import Init.Grind

/-!
# Uniqueness and descent for Gaussian handcuff tests

The input translation estimate and the residues of the coordinates
are from notes/jones-handcuff-unique.md. The variables q, n, z, c
are norms.
-/

namespace Jones.HandcuffSlope
open Lean.Grind Std Lean.Grind.OrderedRing

theorem even_norm (a b : Int) :
    (2*a)*(2*a)+(2*b)*(2*b) = 0 ∨
    4 ≤ (2*a)*(2*a)+(2*b)*(2*b) := by
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    grind
  have ha := sq a
  have hb := sq b
  have he : (2*a)*(2*a)+(2*b)*(2*b) = 4*(a*a+b*b) := by grind
  omega

theorem four_norm (a b : Int) :
    (4*a)*(4*a)+(4*b)*(4*b) = 0 ∨
    16 ≤ (4*a)*(4*a)+(4*b)*(4*b) := by
  have he : (4*a)*(4*a)+(4*b)*(4*b) = 4*((2*a)*(2*a)+(2*b)*(2*b)) := by grind
  have := even_norm a b
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Apply the inverse change to a specialized zero. The translation
has norm z, the old first coordinate has norm n. -/
theorem gap {n q z c : R} (hq : 0 < q)
    (lo : 9*q ≤ 20*z) (hi : 10*z ≤ 19*q)
    (parity : c = 0 ∨ 2 ≤ c) (h1 : z ≤ n+q*c) (h2 : q*c ≤ n+z) :
    0 < n ∧ q ≤ 10*n := by
  rcases parity with h|h
  · rw [h] at h1
    grind
  · have := mul_le_mul_of_nonneg_left h (show 0 ≤ q by grind)
    grind

/-- In the nonzero case a slope of denominator at least two
cannot be a candidate below norm four. -/
theorem sharp_gap {n q z c : R} (hq : 0 < q)
    (lo : 9*q ≤ 20*z) (hi : 10*z ≤ 19*q)
    (res : c = 0 ∨ 4 ≤ c) (h1 : z ≤ n+q*c) (h2 : q*c ≤ n+z) :
    9*q ≤ 20*n ∧ (c ≠ 0 → 21*q ≤ 10*n ∧ (n < 4 → q < 2)) := by
  rcases res with h|h
  · rw [h] at h1
    grind
  · have := mul_le_mul_of_nonneg_left h (show 0 ≤ q by grind)
    grind

/-- After centering and turning, n' ≤ 1 + w, where w is bounded by
the centered real and imaginary parts. -/
theorem decrease {n n' w : R} (hn : 4 ≤ n) (hw : 100*w*w ≤ 25*n*n+361)
    (ht : n' ≤ 1+w) : n' < n := by
  apply Classical.byContradiction
  intro h
  have h1 : n-1 ≤ w := by grind
  have hp : 0 ≤ n-1 := by grind
  have h2 := mul_le_mul_of_nonneg_right h1 hp
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ w by grind)
  have h4 := mul_nonneg (show 0 ≤ n-4 by grind) (show 0 ≤ n-4 by grind)
  grind

theorem geometric {n n' w : R} (hn : 6 ≤ n) (hw : 100*w*w ≤ 25*n*n+361)
    (ht : n' ≤ 1+w) : 5*n' < 4*n := by
  apply Classical.byContradiction
  intro h
  have h1 : 4*n-5 ≤ 5*w := by grind
  have hp : 0 ≤ 4*n-5 := by grind
  have h2 := mul_le_mul_of_nonneg_right h1 hp
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 5*w by grind)
  have h4 := mul_nonneg (show 0 ≤ n-6 by grind) (show 0 ≤ n-6 by grind)
  grind

end Jones.HandcuffSlope
