import Init.Grind

/-!
Numerical estimates in notes/jones-complete-pairs.md, with denominators
cleared. The color sum, averaging and realizations are paper arguments.
-/

namespace Jones.CompletePairs
open Lean.Grind

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
  grind

/-- 4 p³ - 27 (p-a) a² = (2p-3a)² (p+3a). -/
private theorem maxEdge (p a : Int) (ha : 1 ≤ a) (hp : a ≤ p) :
    27*(p-a)*(a^2-1) ≤ 4*p^3 := by
  have := Int.mul_nonneg (sq (2*p-3*a)) (show 0 ≤ p+3*a by omega)
  grind

private theorem cubic (y d : Int) :
    256*d*(y-d)^3 ≤ 27*y^4 := by
  have := Int.mul_nonneg (sq (y-4*d))
    (Int.add_nonneg (Int.mul_nonneg (show 0 ≤ (2 : Int) by decide) (sq y)) (sq (5*y-4*d)))
  grind

/-- Equation (4) with y = 2(x_i+x_j-M) and the uniform bound on n-3/2. -/
theorem edge (n a y : Int) (hn : 3 ≤ n) (ha : 1 ≤ a) :
    64*n*(y-(2*n-3)-a)*(a^2-1) ≤ y^4 := by
  let d := 2*n-3
  by_cases h : a ≤ y-d
  · have := Int.mul_le_mul_of_nonneg_left (maxEdge (y-d) a ha h) (show 0 ≤ n by omega)
    have := Int.mul_le_mul_of_nonneg_right (show n ≤ d by omega)
      (Int.mul_nonneg (sq (y-d)) (show 0 ≤ y-d by omega))
    have := cubic y d
    unfold d at *
    grind
  have := Int.mul_nonneg (show 0 ≤ n by omega) (Int.mul_nonneg
    (show 0 ≤ a-(y-d) by omega)
    (Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ a+1 by omega)))
  have := sq (y*y)
  unfold d at *
  grind

theorem tripleCorrection (b k : Int) (hk : 0 ≤ k) (hle : k ≤ b) (hodd : b % 2 = 1) :
    k^2-k%2 ≤ b^2-1 := by
  by_cases h : k = b
  · subst k
    omega
  have := Int.mul_nonneg (show 0 ≤ b-k-1 by omega) (show 0 ≤ b+k by omega)
  grind

private theorem squareShift (n y : Int) (hn : 3 ≤ n) (h : 0 ≤ 4*y-4*n+1) :
    5*n^2*(4*y-4*n+1)^2 ≤ 6*y^4 := by
  have h₁ : 11*n*(4*y-4*n+1) ≤ 12*y^2 := by
    have := Int.mul_nonneg (show 0 ≤ n-3 by omega) h
    have := sq (2*y-(4*n-1))
    grind
  have h₂ : 0 ≤ 11*n*(4*y-4*n+1) :=
    Int.mul_nonneg (by omega) h
  have := Int.mul_le_mul_of_nonneg_left h₁ h₂
  have := Int.mul_le_mul_of_nonneg_right h₁ (Int.mul_nonneg
    (show 0 ≤ (12 : Int) by decide) (show 0 ≤ y^2 by have := sq y; grind))
  have := sq (y*y)
  grind

/-- Equation (5) with y = x_Δ-2M, incorporating the triple correction. -/
theorem triangle (n y b k : Int) (hn : 3 ≤ n) (hk : 0 ≤ k)
    (hle : k ≤ b) (hodd : b % 2 = 1) :
    5*n^2*(12*(b-1)*(2*y-2*n+1)-9*(b^2-1)+6*(k^2-k%2)) ≤ 18*y^4 := by
  have h₁ := tripleCorrection b k hk hle hodd
  have h₂ : 0 ≤ 5*n^2 := by have := sq n; grind
  have := Int.mul_le_mul_of_nonneg_left h₁ h₂
  by_cases h : 0 ≤ 4*y-4*n+1
  · have := squareShift n y hn h
    have := Int.mul_nonneg h₂ (sq (b-1-(4*y-4*n+1)))
    grind
  have := Int.mul_nonneg h₂ (Int.mul_nonneg (show 0 ≤ b-1 by omega)
    (show 0 ≤ (b-1)-2*(4*y-4*n+1) by omega))
  have := sq (y*y)
  grind

/-- Mixed terms from two and three independent draws, multiplied by 144. -/
theorem momentConstants (n : Int) :
    6*(n^2-1)^2-9*(n-1)^4 ≤ 24*n*(n-1)^2 ∧
    18*(n^2-1)^2-18*(n-1)^4 = 72*n*(n-1)^2 := by
  have := sq ((n-1)*(n-1))
  constructor <;> grind

theorem vertex (x : Int) : 12*x^3 ≤ 4*x^4+9*x^2 := by
  have := sq (x*(2*x-3))
  grind

/-- After summing, a and b are the fourth and third power sums,
and e and t are the edge and triple corrections multiplied by 960. -/
theorem fifthNegative (n a b e t : Int) (hn : 3 ≤ n) (ha : 0 ≤ a)
    (vertices : 960*b ≤ 320*a+120*n*(n-1)*(2*n-1))
    (edges : e ≤ 180*a+15*n^2*(n-1)^2)
    (triples : t ≤ 432*a+72*n^2*(n-1)^2) :
    -960*(a-b)-160*n*(n-1)*(n-2)*(3*n+1)+e+t < 0 := by
  have gap : 0 < 160*(n-2)*(3*n+1)-120*(2*n-1)-87*n*(n-1) := by
    have := sq (n-3)
    grind
  have := Int.mul_pos (Int.mul_pos (show 0 < n by omega) (show 0 < n-1 by omega)) gap
  grind

/-- Expand the nonnegative summand in the third central moment estimate. -/
theorem thirdMoment (z r n : Int) (hi : z ≤ (n-1)*r) :
    z^3 ≤ (n-3)*r*z^2+(2*n-3)*r^2*z+(n-1)*r^3 := by
  have := Int.mul_nonneg (sq (z+r)) (show 0 ≤ (n-1)*r-z by omega)
  grind

end Jones.CompletePairs
