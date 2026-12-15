import Init.Grind

/-!
# Directed paths in the cycle of squares

See notes/jones-cycle-arcs.md. We verify the change of basis, the
arithmetic in the opposite-path estimate and the two boundary jets.
The trace expansion, the diagram and the Laurent degree proof are on paper.
-/

namespace Jones.CycleArcs
open Lean.Grind

/-- Apply W T to the two new basis columns and compare coordinates.
The fourth entry of the new matrix is D times the diagonal return. -/
theorem basis (h u v y : Int) :
    let d := h+1
    let l := u*v*(1+(d-2)*y)
    let r := -u*v*(1-y)*(1+h*y) + h*(u*y-1)*(1-v*y)
    1+h*u*y = d+h*(u*y-1) ∧
    1-u*y = -(u*y-1) ∧
    h*(1+h*u*y-v*y-l) = d*h*(1-v*y)+h*r ∧
    h*(1-u*y-v*y)+l = -r := by
  dsimp
  grind

/-- k is half the cycle length, u the number of removed double
ties, v the number of remaining interior vertices and gain the
additional weight at the chosen active vertex if k = 2. -/
theorem opposite (k u v H L gain : Int) (size : 2 ≤ k)
    (count : u+v = 2*k-2) (many : k-1 ≤ u) (left : 0 < v)
    (first : u+4*v ≤ H) (second : 3*u-k-1+gain ≤ H-L)
    (nonneg : 0 ≤ gain) (small : k = 2 → 2 ≤ gain) :
    2*k < H ∧ L < H := by omega

theorem grouped (k changes : Int) (size : 2 ≤ k)
    (bound : changes ≤ 2) (small : k = 2 → changes ≤ 1) :
    0 < k-changes := by omega

theorem allRemoved (k score : Int) (size : 2 ≤ k)
    (choice : score ≤ 1 ∨ 3 ≤ score) :
    0 < 3*(2*k-2)-k-1 ∧ 2*k-2+score ≠ 2*k := by omega

/-- P = 2^k, Q = 2^(k-1), S = (-1)^k. -/
theorem family (P Q S : Int) (twice : P = 2*Q) :
    -3*Q*(-2*S) = 3*S*P ∧
    1-P^2*(-2*S)-2*S*P^2 = 1 := by grind

/-- Fourth coefficient and determinant, with X^2 = 1. -/
theorem fourth (a b X delta product : Int) (nz : b ≠ 0)
    (jet : 2*product = 3*a*b)
    (det : 256*delta*b^2-64*product-32*X*a*b = 0)
    (sign : X = 1 ∨ X = -1) :
    (X = 1 ∧ 2*b*delta = a) ∨ (X = -1 ∧ 4*b*delta = a) := by
  have eq : (8*delta*b - 3*a - X*a)*b = 0 := by grind
  have h := (Int.mul_eq_zero.mp eq).resolve_right nz
  rcases sign with hX | hX <;> rw [hX] at h <;> grind

/-- Multiply the degree-five expression by two and clear the
fraction using j = 8 delta / a. -/
theorem fifth (a b U V W S j : Int)
    (zero : -36*(U+V) + 16*(4*(U+V+W)-3*(a+b))-48*a+6*j
            + 2*(4*(U+V+W)-6*(a+b)-3*S) = 0) :
    (-10*b+j-S)%6 = 0 := by omega

theorem residue (m b j S : Int) (pos : 0 < b)
    (cases : (m = 2 ∧ (S = 2 ∨ S = -2)) ∨ (m = 4 ∧ S = 0))
    (mul : m*b*j = 8) : (-10*b+j-S)%6 ≠ 0 := by
  intro bad
  have mp : 0 < m*b := Int.mul_pos (by omega) pos
  have jp : 0 < j := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_left (show j ≤ 0 by omega) (Int.le_of_lt mp)
    omega
  have small := Int.mul_le_mul_of_nonneg_left (show 2 ≤ j by omega) (Int.le_of_lt mp)
  rcases cases with ⟨rfl, s⟩ | ⟨rfl, s⟩
  · have : b = 1 ∨ b = 2 := by omega
    rcases this with rfl | rfl <;> omega
  · have : b = 1 := by omega
    subst b
    omega

end Jones.CycleArcs
