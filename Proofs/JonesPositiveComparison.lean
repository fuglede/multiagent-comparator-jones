import Init.Grind

/-!
# Sharp derivative comparison for a positive diagram

Arithmetic of the smoothing calculation and the cycle rank bound in
notes/jones-positive-comparison.md. The diagram and Gauss counts are
on paper. All variables here are integers.
-/

namespace Jones.PositiveComparison
open Lean.Grind

/-- The residue of Im(i^j) is represented by 0, 1 or -1. -/
theorem cube (j : Int) :
    (j^3 - (if j%4 = 1 then 1 else if j%4 = 3 then -1 else 0)) % 4 = 0 := by
  let k := j/4
  have cases : j = 4*k ∨ j = 4*k+1 ∨ j = 4*k+2 ∨ j = 4*k+3 := by
    unfold k
    omega
  have id (a : Int) (h : j = 4*k+a) :
      j^3 = 4*(16*k^3+12*k^2*a+3*k*a^2)+a^3 := by grind
  rcases cases with h | h | h | h
  · have := id 0 (by omega)
    simp only [Int.reducePow] at this
    omega
  · have := id 1 h
    simp only [Int.reducePow] at this
    omega
  · have := id 2 h
    simp only [Int.reducePow] at this
    omega
  · have := id 3 h
    simp only [Int.reducePow] at this
    omega

theorem twin (s χ h : Int) (bit : χ^2 = χ) (degree : s+χ = 2*h)
    (nonzero : 1 ≤ h) :
    2*(2*s+χ+χ*s-s)+s^2+χ = 4*h*(h+1) ∧ 8*h-4 ≤ 2*h*(h+1) := by
  have : 0 ≤ (h-1)*(h-2) := by
    by_cases small : h = 1
    · subst h
      decide
    · exact Int.mul_nonneg (by omega) (by omega)
  grind

/-- A directed cut in a balanced component. A and B count the two
directions of internal sign changes, and f counts boundary forks. -/
theorem cut (edges A B f : Int) (balance : 2*f = edges+2*A-2*B) :
    2*(A+B+f) = edges+4*A := by omega

def term (p q h : Int) := p*(h-2)+q*(h-3)

theorem vertex (p q u v h : Int) (left : p = h-1-u) (right : q = h-v) :
    -2*q+p*(p-1)+q*(q-1)+u*p+v*q = term p q h := by
  unfold term
  grind

theorem large (p q h : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 3 ≤ h) :
    0 ≤ term p q h := by
  unfold term
  exact Int.add_nonneg (Int.mul_nonneg hp (by omega)) (Int.mul_nonneg hq (by omega))

theorem small (p q v h : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 2 ≤ h)
    (right : q = h-v) : -2 + min v 2 ≤ term p q h := by
  by_cases eq : h = 2
  · subst h
    unfold term
    omega
  · have := large p q h hp hq (by omega)
    omega

def base (d U M T : Int) := 2*d*(d-3)+2*U-4*M+2*T

theorem mixed (d U M T : Int) (count : 2*M-2*d ≤ T) :
    2*d*(d-5)+2*U ≤ base d U M T := by
  unfold base
  grind

theorem sixOrMore (d U M T : Int) (size : 3 ≤ d) (u : 0 ≤ U)
    (count : 2*M-2*d ≤ T) : -12 ≤ base d U M T := by
  have := mixed d U M T count
  have := Int.mul_nonneg (show 0 ≤ d-3 by omega) (show 0 ≤ d-2 by omega)
  grind

/-- For four neighbors the full-set case may attain equality in (9).
Here gain includes the surplus in (8) and the four local degree bounds. -/
theorem four (U opposite extra gain : Int) (u : 0 ≤ U) (v : 0 ≤ opposite)
    (g : 0 ≤ gain) (full : 4-U ≤ extra)
    (strict : U = 0 → opposite = 0 → 4 < extra ∨ 0 < gain) :
    -16 < -20+2*U+opposite+extra+gain := by omega

theorem inductionStep (D J F c : Int) (ind : -4*c ≤ J)
    (outside : 4*c ≤ F) (count : -16 < 2*(D-J-F)) (div : D%4 = 0) :
    -4 ≤ D := by omega

theorem shifted (x : Int) : 2*x*(x-1)-4*x+4 = 2*(x-1)*(x-2) ∧
    0 ≤ (x-1)*(x-2) := by
  by_cases le : 2 ≤ x
  · have := Int.mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ x-2 by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ 1-x by omega) (show 0 ≤ 2-x by omega)
    grind

/-- H is the sum of (x-1)(x-2)/2. The gap in (10) is nonnegative. -/
theorem rankBound (v w gap L a c N g H ρ t : Int)
    (pos : 0 ≤ gap) (visits : 4*a ≤ L) (join : 2*(g-1) ≤ 2*(a-c)+N)
    (identity : w-8*v-4*(ρ-t-1) = gap+4*H+(L-4*a)+4*(a-c-g+1)+2*N) :
    8*v+4*(ρ-t-1+H) ≤ w ∧ (v = 0 → w = 0 → ρ+H ≤ t+1) := by
  omega

end Jones.PositiveComparison
