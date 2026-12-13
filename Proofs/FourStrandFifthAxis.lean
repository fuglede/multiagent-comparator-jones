import Proofs.FourStrandFifthCover

/-!
# Bounding the matrix entry in the fifth-root conjugation argument

The scalar hypotheses are those obtained by expanding a negative vector
in the isotropic eigenbasis in notes/four-strand-fifth-axis.md. The variable
`x` is the squared overlap with the chosen point on the axis, `q` is the
squared size on the positive eigenline, and `v` is the signed imaginary
cross term. No extraction of square roots is needed.
-/

namespace Jones.TL₄.FifthRoot
open Lean.Grind Std
open Lean.Grind.OrderedRing

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- From barycentric reduction to the squared overlap estimate. -/
theorem overlap_bound (t x : R) (lo : 0 ≤ t) (ht : 5*t < 4)
    (hx : 0 ≤ x) (scale : x*(1-t^2) = 1) : 9*x < 25 := by
  have pos : 0 < x := by
    have := mul_nonneg hx (sq_nonneg (a := t))
    grind
  have := mul_pos pos (mul_pos (show 0 < 4-5*t by grind) (show 0 < 4+5*t by grind))
  grind

/-- The nonnegative numbers a,b are the squared moduli of the two
isotropic coordinates, with 4ab = (1+q)^2+v^2. -/
theorem isotropic_coordinates (a b x q v : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (cross : 4*a*b = (1+q)^2+v^2) (overlap : 2*x = a+b+1+q) :
    1+q ≤ x ∧ v^2 ≤ 4*x*(x-1-q) := by
  have eq : 4*x*(x-1-q) = v^2+(a-b)^2 := by grind
  have := sq_nonneg (a := a-b)
  have := sq_nonneg (a := v)
  constructor
  · apply Classical.byContradiction
    intro bad
    have := mul_pos (show 0 < x by grind) (show 0 < 1+q-x by grind)
    grind
  · grind

private theorem abs_lt (z bound : R) (pos : 0 < bound) (h : z^2 < bound^2) :
    z < bound ∧ -bound < z := by
  constructor <;> apply Classical.byContradiction <;> intro bad
  · have := mul_nonneg (show 0 ≤ z-bound by grind) (show 0 ≤ z+bound by grind)
    grind
  · have := mul_nonneg (show 0 ≤ -z-bound by grind) (show 0 ≤ -z+bound by grind)
    grind

private theorem disk (a b u w q L : R)
    (unit : a^2+b^2 = 1) (length : u^2+w^2 ≤ L^2) (hl : 0 ≤ L) (hq : 0 ≤ q) :
    (u-q*a)^2+(w-q*b)^2 ≤ (L+q)^2 := by
  have dot : -L ≤ a*u+b*w := by
    have eq : u^2+w^2 = (a*u+b*w)^2+(a*w-b*u)^2 := by grind
    have := sq_nonneg (a := a*w-b*u)
    apply Classical.byContradiction
    intro bad
    have := mul_pos (show 0 < -L-(a*u+b*w) by grind)
      (show 0 < L-(a*u+b*w) by grind)
    grind
  have := mul_nonneg hq (show 0 ≤ L+(a*u+b*w) by grind)
  rw [show (u-q*a)^2+(w-q*b)^2 =
       u^2+w^2+q^2-2*q*(a*u+b*w) by grind]
  grind

private theorem magnitude (C S a b x q v : R)
    (hc : 1 ≤ C) (cu : 5*C ≤ 22) (hyp : C^2-S^2 = 1) (unit : a^2+b^2 = 1)
    (hx : 9*x < 25) (hq : 0 ≤ q) (hqx : 1+q ≤ x)
    (hv : v^2 ≤ 4*x*(x-1-q)) :
    (C*(1+q)-q*a)^2+(S*v-q*b)^2 < 441 := by
  have length : (C*(1+q))^2+(S*v)^2 ≤ (C*(2*x-1-q))^2 := by
    have := mul_nonneg (sq_nonneg (a := C)) (show 0 ≤ 4*x*(x-1-q)-v^2 by grind)
    have := sq_nonneg (a := v)
    rw [show (S*v)^2 = C^2*v^2-v^2 by grind]
    grind
  have L := mul_nonneg (show 0 ≤ C by grind) (show 0 ≤ 2*x-1-q by grind)
  have d := disk a b (C*(1+q)) (S*v) q (C*(2*x-1-q)) unit length L hq
  have upper : C*(2*x-1-q)+q < 21 := by
    have := mul_nonneg (show 0 ≤ 22-5*C by grind) (show 0 ≤ 2*x-1-q by grind)
    grind
  have := mul_pos (show 0 < 21-(C*(2*x-1-q)+q) by grind)
    (show 0 < 21+(C*(2*x-1-q)+q) by grind)
  grind

private theorem imag (S b x q v : R)
    (hs : 25*S^2 ≤ 484) (hb : b^2 ≤ 1) (hx : 9*x < 25)
    (hq : 123 < 100*q) (hqx : 1+q ≤ x) (hv : v^2 ≤ 4*x*(x-1-q)) :
    S*v-q*b < 13 ∧ -13 < S*v-q*b := by
  have vsmall : 4*v^2 < 25 := by
    have := mul_nonneg (show 0 ≤ 25-9*x by grind) (show 0 ≤ x-1-q by grind)
    grind
  have small : (S*v)^2 < (11 : R)^2 := by
    have := mul_nonneg (show 0 ≤ 484-25*S^2 by grind) (sq_nonneg (a := v))
    grind
  have tail : (q*b)^2 < (2 : R)^2 := by
    have := mul_nonneg (sq_nonneg (a := q)) (show 0 ≤ 1-b^2 by grind)
    have := mul_pos (show 0 < 2-q by grind) (show 0 < 2+q by grind)
    grind
  have := abs_lt (S*v) 11 (by grind) small
  have := abs_lt (q*b) 2 (by grind) tail
  grind

/-- All three inequalities used to reduce the entry candidates.
Here (r,i) are the coordinates of d/f and (a,b) those of f^(-3). -/
theorem axis_bounds (C S a b x q v r i : R)
    (hc : 1 ≤ C) (cu : 5*C ≤ 22) (hyp : C^2-S^2 = 1)
    (unit : a^2+b^2 = 1) (ha : 9 ≤ 50*a)
    (hx : 9*x < 25) (hq : 0 ≤ q) (hqx : 1+q ≤ x)
    (hv : v^2 ≤ 4*x*(x-1-q)) (hr : r = C*(1+q)-q*a) (hi : i = S*v-q*b) :
    r^2+i^2 < 441 ∧ r < 13 ∧ (48 < 5*r → i < 13 ∧ -13 < i) := by
  have upper : 50*r ≤ 220+211*q := by
    have := mul_nonneg (show 0 ≤ 22-5*C by grind) (show 0 ≤ 1+q by grind)
    have := mul_nonneg (show 0 ≤ 50*a-9 by grind) hq
    grind
  refine ⟨?_, by grind, ?_⟩
  · rw [hr, hi]
    exact magnitude C S a b x q v hc cu hyp unit hx hq hqx hv
  · intro h
    have := mul_nonneg (show 0 ≤ 22-5*C by grind) (show 0 ≤ 22+5*C by grind)
    have := sq_nonneg (a := a)
    rw [hi]
    exact imag S b x q v (by grind) (by grind) hx (by grind) hqx hv

end Jones.TL₄.FifthRoot
