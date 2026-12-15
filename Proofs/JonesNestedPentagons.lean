import Init.Grind

/-!
# Weighted cycles and nested pentagons

Numerical steps of notes/jones-chord-period.md and
notes/jones-nested-pentagons.md. The geometric inputs are paper results.
-/

namespace Jones.NestedPentagons
open Lean.Grind

theorem shortList (K k f : Int) (length : K = 2*k-f)
    (steps : 0 ≤ f ∧ f ≤ k) (short : k = 4 ∨ k = 5)
    (period : 7 ≤ K) :
    (k = 4 ∧ ((K = 7 ∧ f = 1) ∨ (K = 8 ∧ f = 0))) ∨
    (k = 5 ∧ ((K = 7 ∧ f = 3) ∨ (K = 8 ∧ f = 2) ∨
        (K = 9 ∧ f = 1) ∨ (K = 10 ∧ f = 0))) := by omega

theorem alternatives (l r : Int) :
    30*l*r ≤ 15*(l+r)+15*(l*(l-1)+r*(r-1)) := by
  by_cases h : l ≤ r
  · have := Int.mul_nonneg (show 0 ≤ r-l by omega) (show 0 ≤ r-l by omega)
    grind
  have := Int.mul_nonneg (show 0 ≤ l-r by omega) (show 0 ≤ l-r by omega)
  grind

theorem ten (t q s₄ s₅ score : Int) (triangles : 0 ≤ t) (squares : 0 ≤ s₄)
    (shared : t ≤ 2*q) (choices : 30*s₅ ≤ 15*t+30*s₄)
    (charge : score ≤ 30*s₅-36*s₄) : score < 48+6*t+30*q := by omega

end Jones.NestedPentagons
