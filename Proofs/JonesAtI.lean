import Init.Grind

/-!
# Jones evaluation and derivative at i

See notes/jones-at-i.md. The binary color model, reduction to blocks,
and the derivative calculation are on paper. Here we verify the
scalar recurrences and the strict inequalities used for detection.
-/

namespace Jones.AtI
open Lean.Grind

/-- Twice K under joining at a vertex. Signs are (-1)^degree.
F is twice the logarithmic derivative with respect to D. -/
theorem join (F G a b s t : Int) :
    F+G-(1-s)*(1-t) + (2*a+2*b-(1+s)-(1+t)+(1+s*t)) =
    (F+2*a)+(G+2*b)-2 := by grind

/-- F,G are the original and toggled derivatives, a is the
original number of even-degree vertices. -/
theorem three (F G a s t : Int) :
    -F+2*G-2-2*(s+t)+2*(a-s-t+2) =
    2-(F+2*a)+2*(G+2*(a-s-t)) := by omega

theorem subdivide (K deleted m n : Int) :
    (1-deleted+2*K)+(m+2)-(n+2) =
    2*(K+m-n)-(deleted+(m-1)-n) := by omega

/-- Multiaffine update for a path parameter x doubled by subdivision.
The other factors have product p and sum s. -/
theorem update (p s x : Int) :
    (1-2*x)*p-1+s+2*x =
    2*((1-x)*p-1+s+x)-(p-1+s) := by grind

theorem base :
    (2-1)*(4-1)*(4-1) ≥ (2+4+4-1 : Int) ∧
    (2-1)*(4-1)*(4-1)*(4-1) ≥ (2+4+4+4+1 : Int) := by decide

theorem increase (p s x y : Int) (hp : 1 ≤ p) (xy : x ≤ y)
    (bound : (x-1)*p ≥ s+x) : (y-1)*p ≥ s+y := by
  have h := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ p-1 by omega)
  grind

theorem append (p s x : Int) (hp : 9 ≤ p) (hx : 4 ≤ x)
    (bound : p ≥ s) : p*(x-1) ≥ s+x := by
  have h := Int.mul_nonneg (show 0 ≤ p-9 by omega) (show 0 ≤ x-4 by omega)
  grind

theorem pathLength (k : Nat) (pos : 1 ≤ k) : 2*k ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ]
    by_cases h : k = 0
    · subst k; decide
    · have := ih (by omega)
      omega

theorem gap (l : Nat) (size : 3 ≤ l) : 2*l < 2^l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : l = 2
    · subst l; decide
    · have := ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem squareStep (K c : Int) :
    1-(K+c-1)+2*K = K+3+(-c-1) := by omega

theorem squareBound (j e l power : Int) (hj : 0 ≤ j ∧ j ≤ 2*l)
    (he : 0 ≤ e ∧ e ≤ 2*l) (big : 2*l < power) :
    0 < j-e+power ∧ j-e-power < 0 := by omega

end Jones.AtI
