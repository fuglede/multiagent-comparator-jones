import Init.Grind

/-!
# The genus-fourteen theta junction

See notes/jones-theta-gap.md. The binary form, the signed lift, and
the column cancellation argument are on paper.
-/

namespace Jones.ThetaGap
open Lean.Grind

/-- Truncation modulo z^3. -/
structure Jet where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

instance : Mul Jet where
  mul x y := ⟨x.a*y.a, x.b*y.a+x.a*y.b, x.c*y.a+x.b*y.b+x.a*y.c⟩

instance : Sub Jet where
  sub x y := ⟨x.a-y.a, x.b-y.b, x.c-y.c⟩

def twice : Jet := ⟨0,2,0⟩

def path : Nat → Jet
  | 0 => ⟨1,0,0⟩
  | 1 => twice
  | n+2 => twice * path (n+1) - path n

def junction : Jet :=
  path 10 * path 2 * path 2 - path 4 * path 4 * path 1 * path 1

theorem initial : junction = ⟨-1,0,64⟩ ∧ junction * junction = ⟨1,0,-128⟩ := by
  decide

/-- At z = 1 the determinant of a path on n vertices is n+1. -/
theorem evaluation : (11 : Int)*3^2 - 5^2*2^2 = -1 := by decide

theorem derivative (T : Int) (trace : -4*T = (junction * junction).c) :
    T = 32 ∧ -6*T = -192 := by
  rw [initial.2] at trace
  change -4*T = -128 at trace
  omega

/-- If toggling a column adds one dimension and rank two, its two
weights sum to one at the same degree. -/
theorem unchanged (n r h h' : Int) (old : 2*h = 2*n-r)
    (new : 2*h' = 2*(n+1)-(r+2)) : h = h' := by omega

/-- The extra dimension occurs if i is present or both j,k are.
The coefficient of the three long variables is the mixed difference. -/
def term (D : Int) (i j k : Bool) : Int :=
  if i || (j && k) then D else 1

theorem triple (D : Int) :
    term D true true true
    - term D true true false - term D true false true - term D false true true
    + term D true false false + term D false true false + term D false false true
    - term D false false false = 1-D := by
  simp [term]
  omega

theorem changedShort (r weight h g : Int) (change : 1 ≤ r)
    (price : -6+2*r ≤ weight) (degree : h ≤ g-2+r) :
    -3 ≤ weight+g-h := by omega

theorem larger (L n : Int) (length : 6 ≤ L) (size : 4 ≤ n) :
    3*L-4 < n*(L-2) := by
  have bound := Int.mul_le_mul_of_nonneg_right size (show 0 ≤ L-2 by omega)
  omega

/-- In the leaf contraction p independent pairings remove p
dimensions on the remaining side and contribute rank 2p. -/
theorem leaf (u v p r h k : Int)
    (before : 2*h = 2*(u+v)-(2*p+r))
    (after : 2*k = 2*(v-p)-r) : h = u+k := by omega

/-- Numerator bands of radius 42 have disjoint support at stride 88. -/
theorem bands (s t i j : Int)
    (lo : -42 ≤ i) (hi : i ≤ 42) (lo' : -42 ≤ j) (hi' : j ≤ 42)
    (same : 88*s+i = 88*t+j) : s = t ∧ i = j := by omega

theorem lowerTable (s i L : Int) (size : 3 < s) (base : 2 < 2*s+i)
    (long : 2 ≤ L) : 3*L-4 < s*L+i := by
  have h := Int.mul_nonneg (show 0 ≤ s-3 by omega) (show 0 ≤ L-2 by omega)
  grind

theorem upperTable (s i L : Int) (size : s < 14) (base : 2*s+i < 44)
    (long : 2 ≤ L) : s*L+i < 14*L+16 := by
  have h := Int.mul_nonneg (show 0 ≤ 14-s by omega) (show 0 ≤ L-2 by omega)
  grind

end Jones.ThetaGap
