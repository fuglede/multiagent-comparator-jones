import Init.Grind

/-!
Numerical lemmas for notes/jones-complete-trees.md.
The color sums, graph operations and averaging are paper arguments.
-/

namespace Jones.CompleteTrees
open Lean.Grind

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
  grind

def cost (r : Int) := r*(r^3+15*r^2+45*r+49)

def edge (R r a q : Int) := -12*R*r*(5+R+r)+(2-a+2*R+2*r)*q

/-- Substitution of the leaf shift into the fourth logarithmic coefficient.
The identity is multiplied by four. -/
theorem leafFour (x r q : Int) :
    (-8*r^3-30*r^2-9*r)-4*(6*r^2+3*r-q)-24*(1+2*x)*r =
    -8*r*(r+3)^2-9*r-6*(r^2+2*r)+4*q-48*(x-1)*r := by grind

/-- The order-five shift multiplied by four. The variable z collects
the root term and the already attached neighbors. -/
theorem leafFive (x r a q z : Int) :
    (-4*r^4-44*r^3-45*r^2-5*r)-4*(4*r^3+9*r^2+4*r+(1+a-2*r)*q)
      -4*(1+2*x)*(6*r^2+3*r-q)-48*r^2
      +2*r*(-24*x^2-60*x-9+48*z) =
    -4*cost r-47*r-21*r^2+4*edge (x-1) r a q+96*r*z := by
  unfold cost edge
  grind

/-- The variance increase is bounded using μ(a-μ)² ≤ 4a³/27.
This homogeneous inequality also applies after clearing denominators. -/
theorem maxVariance (a u : Int) (hu : 0 ≤ u) (ha : u ≤ a) :
    27*u*(a-u)^2 ≤ 4*a^3 := by
  have := Int.mul_nonneg (sq (a-3*u)) (show 0 ≤ 4*a-3*u by omega)
  grind

theorem varianceFactor (n a : Int) (hn : 3 ≤ n) (ha : a = max 0 (n-4)) :
    8*a^2 ≤ 9*(n^2-1) ∧ (n+1)*a ≤ n*(n-2) ∧ 3*(n-1)^2 ≤ 4*n*(n-2) := by
  have := sq (n-3)
  by_cases h : n = 3
  · subst n
    rw [show a = 0 by omega]
    decide
  rw [show a = n-4 by omega]
  constructor
  · grind
  constructor <;> grind

private theorem edgeBound (R r a q : Int) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (cap : q ≤ 3*r^2) :
    edge R r a q ≤ 6*r^2*(1+r)-12*R*r*(5+R+r)+2*R*q := by
  have := Int.mul_nonneg ha hq
  have := Int.mul_le_mul_of_nonneg_left cap (show 0 ≤ 2+2*r by omega)
  unfold edge
  grind

private theorem costs (r : Int) (hr : 0 ≤ r) :
    6*r^2*(1+r)+24*r+3*r*(3+r)^2 ≤ cost r ∧
    6*r^2*(1+r)+98*r ≤ cost r := by
  by_cases h : r = 0
  · subst r
    decide
  have h₁ : 0 ≤ r-1 := by omega
  have h₂ := Int.mul_nonneg h₁ hr
  have h₃ := Int.mul_nonneg h₂ hr
  have h₄ := Int.mul_nonneg h₃ hr
  unfold cost
  constructor <;> grind

theorem rootEdge (R r a q : Int) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (cap : q ≤ 3*r^2) :
    edge R r a q+24*r*(R+1) ≤ cost r := by
  have := edgeBound R r a q hr ha hq cap
  have := (costs r hr).1
  have := Int.mul_nonneg hr (sq (2*R+3+r))
  by_cases h : 0 ≤ R
  · have := Int.mul_le_mul_of_nonneg_left cap h
    have := Int.mul_nonneg (Int.mul_nonneg h hr) hr
    have := Int.mul_nonneg (sq R) hr
    have := Int.mul_nonneg h hr
    have := Int.mul_nonneg (sq (3+r)) hr
    grind
  have := Int.mul_nonneg (show 0 ≤ -R by omega) hq
  grind

theorem innerEdge (R r a q : Int) (hR : 0 ≤ R) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (cap : q ≤ 3*r^2) :
    edge R r a q+98*r ≤ cost r := by
  have := edgeBound R r a q hr ha hq cap
  have := (costs r hr).2
  have := Int.mul_le_mul_of_nonneg_left cap hR
  have := Int.mul_nonneg (Int.mul_nonneg hR hr) hr
  have := Int.mul_nonneg (sq R) hr
  have := Int.mul_nonneg hR hr
  grind

theorem grandchild (s t r : Int) (ht : s*(s-1) ≤ 2*t) (hr : 0 ≤ r) :
    120*s*r ≤ (490+18*t)*r := by
  have := sq (18*s-129)
  exact Int.mul_le_mul_of_nonneg_right (show 120*s ≤ 490+18*t by grind) hr

theorem negative (base fifth t v w : Int) (ht : 0 ≤ t) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (core : 10*base < 81*t*v) (forest : 5*fifth ≤ 5*base-42*t*v-30*v*v-60*v*w) :
    fifth < 0 := by
  have := Int.mul_nonneg ht hv
  have := Int.mul_nonneg hv hw
  have := sq v
  grind

end Jones.CompleteTrees
