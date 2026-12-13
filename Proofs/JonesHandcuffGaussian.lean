import Init.Grind

/-!
# Stability under horizontal gluing for the Gaussian handcuff test

See notes/jones-handcuff-gaussian.md. For a piece let x be the norm
of the middle scalar, and a = 10 G + 5 x². The squared version avoids
square roots and divisions in the gluing estimates. The affine
translation bound and skein specialization are separate inputs.
-/

namespace Jones.HandcuffGaussian
open Lean.Grind Std Lean.Grind.OrderedRing

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Composite (x a : R) := 1 ≤ x ∧ 5*x*x+50-19*x ≤ a

def Margin (x a y b : R) := 50 ≤ a*y*y + b*x*x - 19*x*y

private theorem sq (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact mul_nonneg h h
  have := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

/-- At least one of two rational pieces must connect across the seam. -/
theorem rational_pair {x a y b : R}
    (hx : 282 ≤ 100*x) (ha : 0 ≤ a) (hy : 4 ≤ y) (hb : 42*y ≤ 5*b) :
    Margin x a y b := by
  have xp : 0 ≤ x := by grind
  have yp : 0 ≤ y := by grind
  have a0 := mul_nonneg ha (sq y)
  have b0 := mul_le_mul_of_nonneg_right hb (sq x)
  have hxy := mul_le_mul_of_nonneg_right hy xp
  have h1 := mul_le_mul_of_nonneg_right hx (mul_nonneg xp yp)
  unfold Margin
  grind

theorem mixed_pair {x a y b : R}
    (hx : 282 ≤ 100*x) (ha : 0 ≤ a) (hy : Composite y b) :
    Margin x a y b := by
  obtain ⟨hy,hb⟩ := hy
  have xp : 0 ≤ x := by grind
  have yp : 0 ≤ y := by grind
  have a0 := mul_nonneg ha (sq y)
  have b0 := mul_le_mul_of_nonneg_right hb (sq x)
  have h1 := mul_le_mul_of_nonneg_right (show 19 ≤ 7*x by grind)
    (mul_nonneg xp yp)
  have h2 := mul_nonneg (sq (5*y-13)) (sq x)
  have h3 := sq (x-2)
  unfold Margin
  grind

theorem composite_pair {x a y b : R}
    (hx : Composite x a) (hy : Composite y b) : Margin x a y b := by
  obtain ⟨hx,ha⟩ := hx
  obtain ⟨hy,hb⟩ := hy
  have a0 := mul_le_mul_of_nonneg_right ha (sq y)
  have b0 := mul_le_mul_of_nonneg_right hb (sq x)
  have x0 : 0 ≤ x-1 := by grind
  have y0 : 0 ≤ y-1 := by grind
  have s := sq (x-y)
  have t := mul_nonneg (sq (x-1)) (sq (y-1))
  have u := mul_nonneg x0 (sq (y-1))
  have v := mul_nonneg y0 (sq (x-1))
  have w := sq (x-1)
  have z := sq (y-1)
  unfold Margin
  grind

/-- The area estimate rules out zero in every boundary coordinate system.
A nonzero Gaussian integer has norm at least one. -/
theorem after_change {x a y b z g : R} (h : Margin x a y b)
    (transport : a*y*y+b*x*x-19*x*y-19*z ≤ 10*g)
    (zero : z = 0 → g = 0) (discrete : z = 0 ∨ 1 ≤ z) :
    z ≠ 0 ∧ Composite z (10*g+5*z*z) := by
  unfold Margin at h
  unfold Composite
  grind

end Jones.HandcuffGaussian
