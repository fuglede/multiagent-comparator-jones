import Init.Grind

/-!
# Reliability with one missing cycle dimension

Local pole computations, the test for functionals taking one on the
distinguished vector, and dimension consequences. The induction on
binary configurations is in notes/jones-cycle-hyperplane.md.
-/

namespace Jones.CycleHyperplane
open Lean.Grind

section Plane
variable {R : Type} [CommRing R]

/-- Group the independent sets by the types selected on a line of forms.
The three possible types are u, u+w, w. Any two span the same plane,
so the coefficient of each pair is the same. -/
def plane (d a b c e x y z : R) : R :=
  d + a*x + b*y + c*z + e*(x*y + x*z + y*z)

/-- x,y,z are the group weights multiplied by the local variable h. -/
def scaled (d a b c e h x y z : R) : R :=
  d*h^2 + h*(a*x + b*y + c*z) + e*(x*y + x*z + y*z)

theorem clearDouble (d a b c e h x y z : R) :
    h^2 * plane d a b c e x y z =
    scaled d a b c e h (h*x) (h*y) (h*z) := by
  unfold plane scaled
  grind

/-- At one, the three scaled weights specialize to the negatives of
the reciprocal sums. -/
theorem doublePole (d a b c e x y z : R) :
    scaled d a b c e 0 (-x) (-y) (-z) = e*(x*y + x*z + y*z) := by
  unfold scaled
  grind

/-- At minus one only the w term needs scaling. -/
def single (d a b c e h x y z : R) : R :=
  h*(d + a*x + b*y + e*x*y) + z*(c + e*(x+y))

theorem clearSimple (d a b c e h x y z : R) :
    h * plane d a b c e x y z = single d a b c e h x y (h*z) := by
  unfold plane single
  grind

/-- For N other columns with odd multipliers the two lift weights
add to -N/2, so the residue uses only their total count. -/
theorem minusOne (d a b c e x y z N : R) (oddWeights : 2*(x+y) = -N) :
    2 * single d a b c e 0 x y (-z) = -z*(2*c - N*e) := by
  unfold single
  grind

/-- In a projected coloop group the two contraction coefficients
agree, giving the factor 2-N after clearing denominators. -/
theorem coloopFactor (d a b c x y z N : R) (oddWeights : 2*(x+y) = -N) :
    2 * single d a b c c 0 x y (-z) = -z*c*(2-N) := by
  rw [minusOne _ _ _ _ _ _ _ _ _ oddWeights]
  grind

end Plane

/-- A functional taking value one on w distinguishes the two lifts.
Each retained copy of w itself always contributes one. -/
structure Counts where
  left : Nat
  right : Nat
  attached : Nat
  takesLeft : Bool

def lower (p : Counts) : Nat :=
  p.attached + if p.left > 0 ∧ p.right > 0 then 1 else 0

def hits (p : Counts) : Nat :=
  p.attached + if p.takesLeft then p.left else p.right

theorem supportBound (ps : List Counts) :
    (ps.map lower).sum ≤ (ps.map hits).sum := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    have h : lower p ≤ hits p := by
      unfold lower hits
      split <;> split <;> omega
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega

theorem noSingleton (ps : List Counts) (s : Nat)
    (test : 2 ≤ s + (ps.map lower).sum) :
    s + (ps.map hits).sum ≠ 1 := by
  have := supportBound ps
  omega

theorem gap (p b g k h : Nat)
    (missing : p-b-k+2 ≤ p-2*g) (iso : k ≤ g)
    (span : k ≤ h) (extra : k = g → h+3 ≤ b) :
    2*g+2 ≤ b+k ∧ g+3 ≤ b := by omega

end Jones.CycleHyperplane
