import Init.Grind

/-!
# State weights and the binary rank-two test

See notes/jones-seifert-flow.md. The surface description of the
intersection forms and the erasures on knot diagrams are on paper.
-/

namespace Jones.SeifertFlow
open Lean.Grind

theorem loopExponent (c s g k n b d r : Int)
    (genus : c - s + 1 = 2*g)
    (cycles : d = n - s + k)
    (radical : d - 2*r = b - k) :
    2*g - (c-n) + (b-1) = 2*(d-r) := by
  omega

theorem forest (d r : Int) (hr : 0 ≤ r) (hd : 2*r ≤ d) :
    0 ≤ d-r ∧ (d-r = 0 ↔ d = 0) := by
  omega

theorem labels (e v d : Int) (deg : 3*v ≤ 2*e)
    (rank : d = e-v+1) : e ≤ 3*d-3 := by
  omega

section
variable {R : Type} [CommRing R]

/-- Two occurrences of one binary label. Dropping either one
has the same effect on the cycle space. -/
theorem merge (a b x y : R) :
    a*((1-x)*(1-y)+x*(1-y)+(1-x)*y)+b*x*y = a*(1-x*y)+b*(x*y) := by
  grind

/-- The three singletons, like the empty set, support no cycles. -/
def rankTwo (a b c D top : R) :=
  (1-a)*(1-b)*(1-c)+a*(1-b)*(1-c)+(1-a)*b*(1-c)+(1-a)*(1-b)*c+
    D*(a*b*(1-c)+a*(1-b)*c+(1-a)*b*c)+top*a*b*c

theorem odd (a b c x y : R) :
    let D := 2-x-y
    rankTwo a b c D (D*D) - D =
      (D-1)*(a*b+b*c+c*a-(1+a*b*c*(x+y))) := by
  dsimp only [rankTwo]
  grind

theorem even (a b c D : R) :
    rankTwo a b c D D - D =
      (D-1)*(a*b+b*c+c*a-(1+2*a*b*c)) := by
  unfold rankTwo
  grind

end

/-- Compare the three exponents on each side by reflecting
around the signed sum, with both orderings allowed. -/
theorem reflect (a b c m p q r : Int) (h : m = a+b+c) :
    (b+c = p ∧ c+a = q ∧ a+b = r) ↔
    (a = m-p ∧ b = m-q ∧ c = m-r) := by
  omega

end Jones.SeifertFlow
