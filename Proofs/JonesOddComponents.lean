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

/-! The three-component case with zero aggregates. -/

/-- Two source components each split in two. -/
theorem twoMargins (r u s v : R) :
    (r+u)*(s+v)-s*r = r*v+u*s+u*v := by
  grind

/-- The two alternatives forced by planarity when a component
splits in three and the matrices to the two others have zero total. -/
def sixth (a b c x y z : R) : R :=
  -(x^4*b*c + y^4*a*c + z^4*a*b)

theorem sixthOrder (a b c x y z : R) (hr : a+b+c = 0) (hx : x+y+z = 0) :
    (x = 0 → sixth a b c x y z = y^4*a^2) ∧
    (a = 0 → sixth a b c x y z = x^4*b^2) := by
  unfold sixth
  grind

/-- Diagonal contribution of the discrete partition on a triple. -/
theorem tripleFourth (x y z : R) (h : x+y+z = 0) :
    (x^2+y^2+z^2)^2 = 2*(x^4+y^4+z^4) := by
  grind

/-- Twice the leading coefficient when one of the vectors misses
the first of three indices. -/
theorem eighthOrder (y z a b c : R) (h : y+z = 0) :
    (y^4+z^4)*(a^4+b^4+c^4) - 2*(y^4*b^4+z^4*c^4) = 2*y^4*a^4 := by
  grind

/-- In the four-part calculation, contraction of the required
edge leaves this triangle. -/
theorem contractedTree (a b c : R) (h : a+b+c = 0) :
    a*b*(a*c+b*c) + a*c*(b*c) = 0 := by
  grind

end
end Jones.OddComponents
