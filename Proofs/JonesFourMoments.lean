import Init.Grind

/-!
# Four Jones moments on a bipartite graph

See notes/jones-four-moments.md. We check the mixed term on all
two-by-two supports, the Taylor coefficient arithmetic and the
obstruction when the two sides have separated path lengths.
The cloning identity, tree model and positivity proof are on paper.
-/

namespace Jones.FourMoments
open Lean.Grind

def bit (a : Bool) : Int := if a then 1 else 0

/-- Four times the alternating sum of (q^rank-1)/(q-1), q = 1/4.
Rows (a,b), (c,d). Only pairs, triples and the full set contribute. -/
def mixed (a b c d : Bool) : Int :=
  4*(bit a + bit b + bit c + bit d)
  - 4*(bit (a || b) + bit (c || d) + bit (a || c) + bit (b || d))
  + 4*bit (a || b || c || d) + bit ((a && d) != (b && c))

def paths (a b c d : Bool) : Int :=
  bit (a && b && c) + bit (a && b && d) +
  bit (a && c && d) + bit (b && c && d)

theorem rectangle : ∀ a b c d : Bool,
    mixed a b c d =
      4*paths a b c d -
      3*(bit (a && d) + bit (b && c) + 2*bit (a && b && c && d)) := by
  decide

/-- Third-order mixed stars and fourth-order stars and rectangles.
Here A is the star contribution to R and E is the weighted path sum. -/
theorem normalize (T A E U R : Int) (sum : R = A+6*E) :
    4*A + 6*(4*E - 3*(T^2+U)) = 4*R-18*(T^2+U) := by
  grind

/-- Recover raw moments by multiplication by q-1 = -3/4-z²/16+...
with z = log t. F is three times the fourth coefficient of (V-1)/(q-1). -/
theorem moments (T S U R F m2 m3 m4 : Int)
    (mixedSum : F = 8*R-18*(T^2+U))
    (second : m2 = 2*(-3)*T)
    (third : m3 = 6*(-3)*S)
    (fourth : m4 = -6*F-6*T) :
    m2 = -6*T ∧ m3 = -18*S ∧ m4 = -48*R+108*(T^2+U)-6*T := by
  grind

/-- Under path separation, subtracting cutoff times T from S
leaves two nonnegative sums. -/
theorem separated (T S cutoff squares gaps : Int)
    (h : S-cutoff*T = squares+gaps) (p : 0 ≤ squares) (q : 0 ≤ gaps)
    (zero : T = 0) (vanish : S = 0) : squares = 0 ∧ gaps = 0 := by
  rw [zero, vanish, Int.mul_zero] at h
  omega

theorem fourth (T R U : Int) (pos : 0 < U)
    (zero : T = 0) (bound : R ≤ 0) :
    0 < -48*R+108*(T^2+U)-6*T := by
  rw [zero]
  simp
  omega

theorem twoSquares (a : Int) : 108*(2*a^2*(6+4)) = 2160*a^2 := by grind

end Jones.FourMoments
