import Proofs.JonesTriangleTree

/-!
# Large outside components in the Jones detection theorem

Local arithmetic in notes/jones-pair-twins.md. The proof of the
reductions of diagrams and the color expansions are on paper.
-/

namespace Jones.PairTwins
open Lean.Grind
open Jones.TriangleTree

/-- Each cut has twice as many edges as it has incoming edges. -/
theorem equalCuts (positive negative crossing entering leaving : Int)
    (balance : positive = negative)
    (cut₁ : positive+crossing = 2*entering) (cut₂ : negative+crossing = 2*leaving) :
    entering = leaving ∧ positive+negative+2*crossing = 4*entering := by omega

theorem budget (rank triangles d cost gap here other : Int)
    (low : triangles ≤ rank) (link : 0 ≤ d) (nonneg : 0 ≤ cost)
    (rest : 0 ≤ gap) (this : 1 ≤ here) (others : 0 ≤ other)
    (sum : 4*(rank-triangles)+4*d+4*cost+gap+4*(here-1)+4*other = 4) :
    (here = 1 ∧ (1 ≤ d → other = 0)) ∨
    (here = 2 ∧ d = 0 ∧ rank = triangles ∧ cost = 0 ∧ gap = 0 ∧ other = 0) := by
  omega

/-- In a simple acyclic orientation, a second vertex has at most one
incoming edge from the first. -/
theorem singleton (first second external : Int) (min₁ : 2 ≤ first) (min₂ : 2 ≤ second)
    (room : first+external ≤ 2) (simple : second ≤ external+1) : False := by omega

theorem twoNeighbors (internal common : Int) (bit : internal = 0 ∨ internal = 1)
    (deg : common+1+internal = 4) (parity : (1+1+internal)%2 = 0) :
    common = 3 ∧ internal = 0 := by omega

theorem square (third : Int) (bit : third = 0 ∨ third = 1)
    (parity : (1+1+third)%2 = 0) : third = 0 := by omega

theorem remainingMarks (n m t marks : Int) (rank : m-n+1 = t)
    (sum : n+marks+3 = m) : marks = t-4 := by omega

/-- A new insertion has leading coefficient 8, compared to 2 for a mark. -/
theorem correction (r a b : Int) :
    -294-216*r+8*6*a-3*8*2*b-6*(-36-24*r) = -78-72*r+48*(a-b) := by omega

theorem root (a b : Int) :
    interaction 0 a b + 48*(a-b) ≤ 9*a+15*b+55 := by
  have sq := Int.sq_nonneg (8*(a-b)-17)
  unfold interaction
  grind

/-- Transfer the estimate to the child charges used at an unmarked vertex. -/
theorem noMark (a b : Int) (pa : 0 ≤ a) (pb : 0 ≤ b) :
    interaction 0 a b + 48*(a-b) ≤ 24*(a+b)+55 := by
  have := root a b
  omega

theorem finish (c4 c5 t r : Int) (marks : 4 ≤ t) (nonneg : 0 ≤ r)
    (bound : c5-6*c4 ≤ -78-72*r+55+24*(t-4)-33*t) :
    c5 < 6*c4 := by omega

end Jones.PairTwins
