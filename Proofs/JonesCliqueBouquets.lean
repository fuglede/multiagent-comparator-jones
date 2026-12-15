import Init.Grind

/-!
Numerical lemmas for notes/jones-clique-bouquets.md. Real inequalities
are homogeneous with denominators cleared, so the integer estimates
extend by density. The graph and color arguments are paper proofs.
-/

namespace Jones.CliqueBouquets
open Lean.Grind

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
  grind

/-- The possible negative weight of the single rank-four relation type
at q = n/d between four and eight. -/
theorem rankFour (n d : Int) (hd : 0 ≤ d) (hn : 4*d ≤ n) :
    9*(n-2*d)*(n-4*d)*(8*d-n) ≤ 4*(n-d)^3 := by
  have := Int.mul_nonneg (sq (n-6*d)) (show 0 ≤ n-2*d by omega)
  have := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ n-4*d by omega)
    (show 0 ≤ n+2*d by omega)) (show 0 ≤ n-d by omega)
  have := Int.mul_nonneg (sq d) hd
  grind

/-- If every pair sums to at most one, the cubic term with coefficient
17/9 and the three quadratic terms leave a positive margin in M. -/
theorem active (a b c d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a+b ≤ d) (hbc : b+c ≤ d) (hca : c+a ≤ d) :
    d^3 ≤ 8*(9*d^3-9*d*(a*b+b*c+c*a)-17*a*b*c) := by
  have hd : 0 ≤ d := by omega
  have pairs : 4*(a*b+b*c+c*a) ≤ 3*d*d := by
    have := Int.mul_nonneg (show 0 ≤ d-a-b by omega) (show 0 ≤ d+a+b by omega)
    have := Int.mul_nonneg (show 0 ≤ d-b-c by omega) (show 0 ≤ d+b+c by omega)
    have := Int.mul_nonneg (show 0 ≤ d-c-a by omega) (show 0 ≤ d+c+a by omega)
    have := sq (a-b)
    have := sq (b-c)
    have := sq (c-a)
    grind
  have cubic : 8*a*b*c ≤ d^3 := by
    have := Int.mul_le_mul_of_nonneg_right hab
      (Int.mul_nonneg (show 0 ≤ b+c by omega) (show 0 ≤ c+a by omega))
    have := Int.mul_le_mul_of_nonneg_right hbc
      (Int.mul_nonneg hd (show 0 ≤ c+a by omega))
    have := Int.mul_le_mul_of_nonneg_right hca (sq d)
    have := Int.mul_nonneg ha (sq (b-c))
    have := Int.mul_nonneg hb (sq (a-c))
    have := Int.mul_nonneg hc (sq (a-b))
    grind
  have := Int.mul_le_mul_of_nonneg_left pairs hd
  grind

/-- Combining the degree equation with the remaining cost at the center. -/
theorem center (s h b : Int) (hh : 0 ≤ h) (hb : 0 ≤ b) (h₄ : 1 ≤ h+b)
    (degree : 6*h+b ≤ 2*s) (cost : (s-1)*(s-2) ≤ 2+2*h) :
    (h = 1 ∧ b = 0 ∧ s = 3) ∨ (h = 0 ∧ 1 ≤ s ∧ s ≤ 3) := by
  by_cases hs : 4 ≤ s
  · have := Int.mul_nonneg (show 0 ≤ s-4 by omega) (show 0 ≤ s by omega)
    grind
  omega

theorem privateValue (x : Int) (h : (x-1)*(x-2) ≤ 2) : 0 ≤ x ∧ x ≤ 3 := by
  by_cases neg : x < 0
  · have := sq x
    grind
  by_cases big : 4 ≤ x
  · have := Int.mul_nonneg (show 0 ≤ x-4 by omega) (show 0 ≤ x by omega)
    grind
  omega

/-- The private x values are listed in descending order. The integer a
is twice the petal contribution to the center exponent equation.
Here all four-cliques have private ties. -/
def row (l x y z k a d : Int) : Prop :=
  a = 2*l-k ∧
  ((l = 3 ∧ d = 6-x-y-z ∧ x = 3 ∧ 1 ≤ y ∧ y ≤ 2 ∧ 0 ≤ z ∧ z ≤ 1 ∧
    ((y = 1 ∧ k = 2) ∨ (y = 2 ∧ (k = 3 ∨ k = 4+z)))) ∨
   (l = 2 ∧ d = 3-x-y ∧ 0 ≤ y ∧ y ≤ 1 ∧
    ((x = 1 ∧ k = 0) ∨ (x = 2 ∧ ((y = 0 ∧ k = 2) ∨ (y = 1 ∧ (k = 3 ∨ k = 4)))))) ∨
   (l = 1 ∧ d = 1-x ∧ 0 ≤ x ∧ x ≤ 1 ∧ k = 2*x))

theorem petal (l x y z k a d : Int) (hr : row l x y z k a d) :
    0 ≤ 2*d ∧ 2*d ≤ a ∧
    (2*d = a → (k = 0 ∨ k = 2 ∨ k = 4) ∧
      (l = 3 → z = 0 ∧ y+d = 3) ∧
      (l = 2 → y = 0 ∨ (x = 2 ∧ k = 4 ∧ d = 0)) ∧
      (l = 1 → x = 0 ∨ (k = 2 ∧ d = 0))) := by
  unfold row at hr
  omega

/-- When h = 1 the unique four-clique has no private tie. -/
theorem untied (x y z : Int) (h : x+y+z = 3) (hz : z = 0)
    (hx : x ≤ 2) (hy : y ≤ x) : x = 2 ∧ y = 1 := by omega

theorem nextTerm (k eps : Int) (hk : k = 0 ∨ k = 2 ∨ k = 4)
    (he : eps = 0 ∨ eps = 1) (ht : k = 0 → eps = 0) :
    2*eps ≤ k ∧ (2*eps = k → k = 0 ∨ (k = 2 ∧ eps = 1)) := by omega

end Jones.CliqueBouquets
