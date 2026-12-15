import Init.Grind

/-!
# Joining components of the graph on pairs

The numerical identities and inequalities of notes/jones-pair-components.md.
The rank count, the restrictions on supports and the color expansions
are paper inputs.
-/

namespace Jones.PairComponents
open Lean.Grind

theorem path (m S C t N : Int) (sum : S = m-1) (expense : C+4+N = 2*t) :
    S+2+2 = m+3 ∧ C+2*(2-1)+2*(2-1)+N = 2*t := by omega

theorem enlargement (dim rank s u genus : Int) :
    2*(dim+s+u)-(rank+2*u)-2*(genus+s) = 2*dim-rank-2*genus := by omega

theorem ranks (m n g t d missing cost : Int)
    (edges : 2*(m-n)+2*cost+2*missing = 2*t)
    (links : d = missing-g+1)
    (lower : t ≤ m-n+g) (tree : 0 ≤ d) (nonneg : 0 ≤ cost) :
    (m-n+g-t)+d+cost = 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧ (d = 1 → m-n+g = t ∧ cost = 0) := by
  omega

/-- At least one edge per pair of components in a support. -/
theorem components (n : Int) (small : n*(n-1) ≤ 2*n) : n ≤ 3 := by
  by_cases le : n ≤ 3
  · exact le
  have := Int.mul_nonneg (show 0 ≤ n-4 by omega) (show 0 ≤ n by omega)
  grind

theorem twoSizes (a b : Int) (pa : 1 ≤ a) (pb : 1 ≤ b) (few : a*b ≤ 2) :
    a+b ≤ 3 := by
  have := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-1 by omega)
  grind

theorem threeSizes (a b c : Int) (pa : 1 ≤ a) (pb : 1 ≤ b) (pc : 1 ≤ c)
    (few : a*b+a*c+b*c ≤ 3) : a = 1 ∧ b = 1 ∧ c = 1 := by
  have := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-1 by omega)
  have := Int.mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ c-1 by omega)
  have := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ c-1 by omega)
  grind

theorem star (m S C t N : Int) (sum : S = m) (expense : C+N = 2*t) :
    S+3 = m+3 ∧ C+3*(3-1)+(N-6) = 2*t := by omega

/-- Eight times the fifth coefficient correction of (4). -/
theorem restoration (a k η : Int) (cases : k = 1 ∨ k = 2) :
    -3*(4*k^2-8*a*k+4*(k%2))+6*8*k*η = 8*(3*k*(a-1)+6*k*η) := by
  rcases cases with h | h <;> subst k <;> simp only [Int.reduceMod] <;> grind

/-- Q = 3(a^2-1)/4. Multiply the bound by four. -/
theorem long (a k η : Int) (length : a = 3 ∨ 5 ≤ a) (copies : k ≤ 2)
    (bit : η = 0 ∨ η = 1) :
    4*(3*k*(a-1)+6*k*η) ≤ (3*a+8*η)*(a^2-1) := by
  have := Int.mul_nonneg (show 0 ≤ 2-k by omega) (show 0 ≤ a-1+2*η by omega)
  rcases length with h | h
  · subst a
    rcases bit with e | e <;> subst η <;> grind
  have step : 8*(a+1) ≤ a*(a^2-1) := by
    have := Int.mul_nonneg (show 0 ≤ a-5 by omega) (show 0 ≤ a+4 by omega)
    have lower : 8 ≤ a*(a-1) := by grind
    have := Int.mul_nonneg (show 0 ≤ a*(a-1)-8 by omega) (show 0 ≤ a+1 by omega)
    grind
  have := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ a+1 by omega)
  rcases bit with e | e <;> subst η <;> grind

theorem pentagon (t p L : Int) (marks : 2 ≤ t) (two : t = 2 → L ≤ 3) :
    (t = 2 ∧ -132+24*L+36 < 0) ∨
    (3 ≤ t ∧ -18*t+36 < 0 ∧ (2 ≤ p → -6*t-12*p+36 < 0)) := by omega

end Jones.PairComponents
