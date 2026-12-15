import Init.Grind

/-!
# Second derivative on polygon dissections

See notes/jones-polygon-second.md. This module verifies the coefficient
arithmetic and bounds after the color and face expansions on paper.
-/

namespace Jones.PolygonSecond
open Lean.Grind

/-- Two different flip variables in the logarithm. -/
theorem flips (x y : Int) :
    2*(-x*y)-2*x*y = -4*x*y ∧ 2*x*y-2*x*y = 0 := by grind

theorem crossingSum (B equal mixed : Int) (moment : equal+mixed = 0)
    (derivative : -4*(B+equal-mixed) = 0) : B = 2*mixed := by omega

/-- Four times equation (6), before cancelling the adjacent-pair sum R.
Z is Var(nu), X and L are its covariances with the edge and isolate counts. -/
theorem covariance (n m o R P H Z X L : Int) :
    -4*(P-2*m+n)+n+3*(n-2*o)+4*R +
      4*Z-8*m+(-2*o-4*R)-8*X-4*L-8*H =
    4*(-2*o-2*H-P+Z-2*X-L) := by omega

theorem overlap (P f d len face diag : Int) :
    -P+(P-f+d)-2*(-len)-(-face+diag) =
    2*len+face-f + d-diag := by omega

/-- The diagonal contributes its square and four times its sum. -/
theorem adjacent (u v : Int) : -(16*u*v) = 4*(-4*u*v) := by grind

theorem rootStep (p : Int) :
    3*(8+2*p)+24 = 2*(3*p+24) := by omega

theorem triangle (c i j h : Int) (neg : c < 0)
    (si : -1 ≤ i) (sj : -1 ≤ j) (sh : h ≤ 1) :
    -5*c+16 ≤ c*(6+i+j+h-c)+(c-8)*(4-i-j+(c-8)) := by
  have := Int.mul_nonneg (show 0 ≤ -c by omega) (show 0 ≤ 1-h by omega)
  grind

/-- Last pair with X=2^t, Y=2^s. -/
theorem lastPair (x y c : Int) (x0 : 16 ≤ x) (y0 : 0 ≤ y)
    (formula : 3*c = -8*(3+(x-4)*y)) : 20*(x*y) < -10*c := by
  have := Int.mul_nonneg (show 0 ≤ x-16 by omega) y0
  grind

theorem oldFace (c m j : Int) (lim : -m ≤ c ∧ c ≤ m) (signs : 0 ≤ j ∧ j ≤ 9) :
    -m*m-9*m ≤ c*(j-c) := by
  have := Int.mul_nonneg (show 0 ≤ m-c by omega) (show 0 ≤ m+c by omega)
  have := Int.mul_nonneg (show 0 ≤ m+c by omega) (show 0 ≤ j by omega)
  have := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 9-j by omega)
  grind

theorem oldDiagonal (d j : Int) (signs : 0 ≤ j ∧ j ≤ 6) :
    -9 ≤ d*(j+d) := by
  have := Int.mul_nonneg (show 0 ≤ 6-j by omega) (show 0 ≤ 6+j by omega)
  have := Int.sq_nonneg (2*d+j)
  grind

theorem oldCost (x : Int) (size : 16 ≤ x) :
    (4*x)^2+9*(4*x)+9+8+8 ≤ 32*x^2 := by
  have := Int.mul_nonneg (show 0 ≤ x-16 by omega) (show 0 ≤ x by omega)
  grind

theorem growth (t : Nat) (size : 6 ≤ t) : 10*t ≤ 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 5
    · subst t; decide
    · have := ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem compareCost (t s : Nat) (size : 6 ≤ t)
    (count : 18*s+4 = 3*t+4*2^t) :
    32*t*4^t ≤ 4*2^(t+s) := by
  have big := growth t size
  have powers : 2^(t+t) ≤ (2:Nat)^s := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at powers
  rw [show (4:Nat)^t = 2^t*2^t from Nat.mul_pow 2 2 t, Nat.pow_add 2 t s,
    Nat.mul_assoc 32]
  have bound := Nat.mul_le_mul_right (2^t*2^t) (show 8*t ≤ 2^t by omega)
  rw [Nat.mul_assoc 8] at bound
  have step := Nat.mul_le_mul_left (2^t) powers
  omega

theorem base : (9624:Nat) > 16*2^(4+4) := by decide

theorem tipCount (t s : Nat) (size : 4 ≤ t) (even : t%2 = 0) (steps : 4 ≤ s) :
    let k := (t-2)/4
    let l := s+t/2-3-2*k
    3*k ≤ t-3 ∧ s-2 ≤ l ∧ l ≤ s-1 ∧
    5+2+4*k+2*l = t+2*s+1 := by
  dsimp
  omega

theorem bound (B power a b w : Int) (big : 16*power < B)
    (eq : B = 2*a*w) (ha : 0 ≤ a) (hw : w ≤ 8*b) :
    power < a*b := by
  have := Int.mul_le_mul_of_nonneg_left hw ha
  grind

end Jones.PolygonSecond
