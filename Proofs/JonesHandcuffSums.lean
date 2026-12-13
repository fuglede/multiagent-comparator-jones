import Init.Grind

/-!
# Four color-two ends after horizontal sums

See notes/jones-handcuff-sums.md. The generic skein identification of
the change of basis is an input. This file checks the cleared bilinear
identity, the two endpoint degree tests, and their incompatibility.
-/

namespace Jones.HandcuffSums

open Lean.Grind

section Matrix
variable {R : Type} [CommRing R]

def dim (h : R) := h+1
def top (h : R) := h*h+h-1

def row0 (h a b c : R) := h*a + dim h*h*b + top h*h*c
def row1 (h a b c : R) := h*a + dim h*(h-1)*b - top h*c
def row2 (h a b c : R) := h*a - dim h*b + c

theorem middle (h a b c x y z : R) :
    row1 h (row0 h a b c * row0 h x y z)
      (row1 h a b c * row1 h x y z) (row2 h a b c * row2 h x y z) =
    dim h*dim h*h * (h*h*(a*y+b*x) + dim h*(h-1)*(h-1)*b*y
      + top h*(b*z+c*y) + dim h*top h*(h-1)*c*z) := by
  unfold row0 row1 row2 dim top
  grind

end Matrix

def Tie (a b c : Int) : Prop :=
  (a = b ∧ c ≤ a) ∨ (a = c ∧ b ≤ a) ∨ (b = c ∧ a ≤ b)

theorem nonintegral_test (p q : Int) (hp : Tie 0 (2-2*p) (4-6*p))
    (hq : Tie 0 (2+2*q) (4+6*q)) : p-q = 2 := by
  unfold Tie at *
  omega

theorem integral_test (p q : Int) (hp : Tie (-1) (1-2*p) (1-6*p))
    (hq : Tie (-1) (1+2*q) (1+6*q)) (h : 2 ≤ p-q) :
    p = 1 ∧ q = -1 := by
  unfold Tie at *
  omega

/-- After recoupling, there are six nonzero summands. Only terms
10 and 21 can lead, and a tie requires l=2k. -/
theorem extremal (k l : Int) (hk : 1 ≤ k) (hl : 2 ≤ l) :
    -l-1 < k-1 ∧ k-l < k-1 ∧ k-3*l-1 < k-1 ∧
    3*k-3*l+1 < 3*k-l-1 ∧
    (k-1 = 3*k-l-1 ↔ l = 2*k) := by
  omega

/-- k,k' are floors and l',l the corresponding ceilings. -/
theorem incompatible (k l k' l' : Int) (hs : 2 ≤ k ∨ 2 ≤ k')
    (h : l ≤ k'+1) (h' : l' ≤ k+1) :
    ¬(l = 2*k ∧ l' = 2*k') := by
  omega

end Jones.HandcuffSums
