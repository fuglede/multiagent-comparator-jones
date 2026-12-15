import Init.Grind

/-!
Numerical steps in notes/jones-pair-degree.md. The deductions from
a diagram to these hypotheses and the Jones expansions are on paper.
-/

namespace Jones.PairDegree
open Lean.Grind

/-- Component counts in the twin reduction. -/
theorem twinStep (c v d k l : Int) (attached : k + 2*l ≤ 2*d)
    (ih : c-2-k ≤ 2*(v-d)+2*l) : c ≤ 2*v+2 := by omega

/-- Smoothing a minimum-degree vertex when there are no twins. -/
theorem smoothStep (c v d l mixed halfEdges rest : Int) (hd : 2 ≤ d)
    (nonneg : 0 ≤ mixed) (attached : 3*l ≤ halfEdges)
    (missing : d*d-mixed ≤ halfEdges)
    (increase : 2*v = 2*rest+d+mixed+halfEdges)
    (ih : c-1-2*d ≤ 2*rest+2*l) : c ≤ 2*v+2 := by
  have := Int.mul_nonneg (show 0 ≤ d-2 by omega) (show 0 ≤ d-1 by omega)
  grind

/-- The nonzero-rank cases of the degree estimate. -/
theorem lossBound (c v r span : Int) (size : c ≤ 2*v+2) (rank : 1 ≤ r)
    (width : 4 ≤ span ∨ (span = 3 ∧ v = 1)) :
    c-r-span ≤ max 0 (2*v-3) := by omega

/-- Combining the charges for two groups of attached components. -/
theorem mergeLoss (v w : Int) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    max 0 (2*v-5) + max 0 (2*w-5) ≤ max 0 (2*(v+w)-5) := by omega

theorem octahedron (v x : Int) (hv : v ≤ 3) (hx : x ≤ 3) :
    0 < 2*(4-x)-max 0 (2*v-5) := by omega

theorem fourClique (v x : Int) (hx : x ≤ 3) (budget : x+v ≤ 5) :
    0 < 2*(3-x)-max 0 (2*v-5) ∨ (x = 3 ∧ v ≤ 2) := by omega

private def cost (x : Int) : Int := if x = 0 ∨ x = 3 then 1 else 0

/-- The three other entries in increasing order for a tied site with x = 3. -/
theorem exception (v a b c : Int) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 3)
    (total : a+b+c = 3-v)
    (budget : cost a + cost b + cost c ≤ 1)
    (tight : v = 0 → cost a + cost b + cost c = 1) :
    a = 0 ∧ b = 1 ∧ ((v = 0 ∧ c = 2) ∨ (v = 1 ∧ c = 1)) := by
  unfold cost at *
  omega

/-- b sums the four triangle lengths after the triple corrections.
The last variable includes the edge costs and any new leaf term. -/
theorem fourth (v b extra : Int) (hb : 4 ≤ b) (he : 0 ≤ extra)
    (hv : v = 0 ∨ v = 1) :
    6 ≤ -12-18 + (3*b-36+36*(2-v)) - 12*(-1-v) + extra := by omega

/-- Replacing three entries preserves both moments in the complete graphs. -/
theorem moments (a : Int) :
    (a+1)+(a+2)+(a+6) = a+(a+4)+(a+5) ∧
    (a+1)^2+(a+2)^2+(a+6)^2 = a^2+(a+4)^2+(a+5)^2 := by
  constructor <;> grind

end Jones.PairDegree
