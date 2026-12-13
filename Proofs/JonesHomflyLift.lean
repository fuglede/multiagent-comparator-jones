import Init.Grind

/-!
# Low canonical genus HOMFLY reconstruction

See notes/jones-homfly-lift.md. The degree bounds and specializations
are inputs. This file checks the algebra of the lift, division by the
second factor, and the degree inequalities.
-/

namespace Jones.HomflyLift
open Lean.Grind

section Formula
variable {R : Type} [CommRing R]

def root (x X : R) := x+X-2
def sl2 (x X u : R) := u*u+4*u-root x X
def lift (x X u a b : R) := 1+(root x X-u)*(a+(u+2)*b)

theorem normalized (x X a b : R) : lift x X (root x X) a b = 1 := by
  unfold lift
  grind

theorem jones (t T a b : R) (inv : t*T = 1) :
    let u := t+T-2
    sl2 (t*t) (T*T) u = 0 ∧
      lift (t*t) (T*T) u a b = 1+u*(u+3)*(a+(t+T)*b) := by
  dsimp only [sl2, root, lift]
  grind

/-- After division by the linear factor, reduce u² using the
quadratic. -/
theorem reduce (x X u a b c : R) :
    a+b*u+c*u*u =
    (a+c*root x X-2*(b-4*c))+(u+2)*(b-4*c)+c*sl2 x X u := by
  unfold sl2
  grind

theorem cleared (x X u : R) (inv : x*X = 1) :
    x*x*(root x X-u)*(-sl2 x X u) =
      (1-(u+2)*x+x*x)*(1-((u+2)*(u+2)-2)*x+x*x) := by
  unfold sl2 root
  grind

theorem conway (u a b r : R) :
    lift 1 1 u a b+(root 1 1-u)*(-sl2 1 1 u)*r =
      1-u*(a+(u+2)*b)+u*u*(u+4)*r := by
  unfold lift sl2 root
  grind

end Formula

/-- The highest-degree term in the reciprocal series comes only
from its second (quadratic in u) linear-in-x contribution. -/
theorem unique_degree (j : Int) :
    1+2*(j-1) < 2*j ∧ 2+2*(j-1) = 2*j ∧
    3+2*(j-2) < 2*j ∧ 2+2*(j-3) < 2*j ∧ 2*(j-4) < 2*j := by
  omega

theorem signs (g k : Int) (hg : 0 < g)
    (bound : 0 < g-k → 2*((g-k)-1) ≤ g-3) :
    g+1 ≤ 2*k ∧ (g ≤ 2 → g ≤ k) := by
  omega

end Jones.HomflyLift
