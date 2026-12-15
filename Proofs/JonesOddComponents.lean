import Init.Grind

/-!
# Local identities in the sign-character expansion for Jones twists

See notes/jones-odd-components.md for the graph argument. The parameter
in the cleared identity is the sum of rates on the two edges meeting
the split vertex. The triangle hypothesis makes its tree sum zero.
-/

namespace Jones.OddComponents
open Lean.Grind

section
variable {R : Type} [CommRing R]

/-- Attaching a part at both ends or at just one end has total zero
when its two exponential weights are reciprocal. -/
theorem attachment (u v : R) (h : (1+u)*(1+v) = 1) :
    u+v+u*v = 0 := by
  grind

/-- All connected subsets of the four-cycle, with alternating rates. -/
theorem fourCycle (u v : R) (h : (1+u)*(1+v) = 1) :
    u^2*v^2 + 2*u^2*v + 2*u*v^2 = -(u+v)^2 := by
  grind

/-- Twice the cubic coefficient on a triangle, including its cycle. -/
theorem triangle (a b c : R) :
    a^2*(b+c) + b^2*(a+c) + c^2*(a+b) + 2*a*b*c =
      (a+b+c)*(a*b+b*c+c*a)-a*b*c := by
  grind

def splitTree (a b c x y : R) : R :=
  c*(x+y)*(a+b-x-y) + b*x*(a-x) + a*y*(b-y)

/-- The split tree sum and abc have the same weak sign over the reals. -/
theorem splitSquare (a b c x y : R) (h : a*b+b*c+c*a = 0) :
    (a+b)*splitTree a b c x y = -(b*x-a*y)^2 ∧
    (a+b)*(a*b*c) = -(a*b)^2 := by
  unfold splitTree
  grind

theorem singleEdge (a x y : R) :
    splitTree a 0 0 x y = -a*y^2 ∧
    splitTree 0 0 a x y = -a*(x+y)^2 := by
  unfold splitTree
  grind

/-- The two choices of mixed part together recover the aggregate. -/
theorem fifthOrder (a b x y : R) (h : x+y = 0) :
    -a*x^4-b*y^4 = -(a+b)*x^4 := by
  grind

end
end Jones.OddComponents
