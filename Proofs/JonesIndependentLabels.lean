import Init.Grind

/-!
# The independent-label tests through genus three

See notes/jones-independent-labels.md for the two-variable lift.
The state formula, complementary nullities and Laurent limits
are paper arguments.
-/

namespace Jones.IndependentLabels
open Lean.Grind

section
variable {R : Type} [CommRing R]

theorem factors (x y u : R) (h : x*y = 1) :
    let a := x+y-2
    x*a = (1-x)^2 ∧
    (a-u)*(a-u^2-4*u) = a^2-5*a*u+(4-a)*u^2+u^3 ∧
    x*(4-a) = 6*x-x^2-1 := by
  dsimp only
  grind

theorem jones (t s : R) (h : t*s = 1) :
    let u := t+s-2
    (1-t^2)^2 = t^2*u*(2+t+s) ∧ t^2+s^2-2 = u^2+4*u := by
  dsimp only
  grind

end

theorem exponents (g r n k : Int)
    (rank : n = 2*r+k) :
    (2*g-n)+k-2*g = -2*r := by
  omega

/-- After multiplying the evaluation at one by a positive common
denominator, the sum on each same-sign edge is at most that
denominator. Every cross-edge term costs at least one. -/
theorem graphTest (p n ep en w h c : Int)
    (six : p+n = 6) (pos : ep-p = -1) (neg : en-n = -1)
    (bound : h ≤ (ep+en)*w-c) (value : h = 4*w) (hc : 0 ≤ c) :
    ep+en = 4 ∧ c = 0 := by
  have he : ep+en = 4 := by omega
  rw [he] at bound
  omega

end Jones.IndependentLabels
