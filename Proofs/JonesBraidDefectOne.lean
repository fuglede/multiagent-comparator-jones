import Init.Grind

/-!
# The real-part bound on a full generator bundle

See notes/jones-braid-defect-one.md for the second coefficient
calculation and its use in a Jones twist line.
-/

namespace Jones.BraidDefectOne
open Lean.Grind
section
variable {R : Type} [CommRing R]

/-- With A=-u/2+if and B=-v/2+ij, the left hand side is
-8 Re(A B conjugate(1+A+B)). -/
theorem realNumerator (u v f j : R) :
    (u*v-4*f*j)*(u+v-2)+4*(u*j+v*f)*(f+j) =
      u*v*(u+v-2)+4*(v*f^2+2*f*j+u*j^2) := by
  grind

/-- The gap after clearing the denominator is a positive term
and a square. -/
theorem strictGap (u v f j : R) :
    let n := u+v-2
    n*(u*v*n+4*(v*f^2+2*f*j+u*j^2))-
      (u*v-1)*(n^2+4*(f+j)^2) =
      n^2+4*((v-1)*f-(u-1)*j)^2 := by
  dsimp only
  grind

theorem side (a b : R) :
    (1-a)*(1-b)+a*(1-b)+(1-a)*b = 1-a*b := by
  grind

theorem singleSide (a b : R) :
    1+a+b+a*b = (1+a)*(1+b) := by
  grind

theorem radicalWeights (x y : R) (h : x*y = 1) :
    let d := 2-x-y
    x*y = 1 ∧ (1-x)*y+x*(1-y) = -d ∧ (1-x)*(1-y) = d := by
  dsimp only
  grind

end

theorem sizes (u v : Int) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    u+v-2 ≤ u*v-1 := by
  have h := Int.mul_nonneg (show 0 ≤ u-1 by omega) (show 0 ≤ v-1 by omega)
  grind

end Jones.BraidDefectOne
