import Init.Grind

/-!
# The two signatures of the three-strand pairing

In a basis with gluing form diag(1,sign), write M = I + N. The entries
of N are x,u,v,w in row order, each given by its real and imaginary parts.
The trace hypothesis is det N = 0. See notes/jones-singular-powers.md.
-/

namespace Jones.SingularNorm
open Lean.Grind Std Lean.Grind.OrderedRing

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem cross (a b c d : R) (pos : 0 ≤ a+b)
    (norm : a*b = c^2+d^2) : -(a+b) ≤ 2*c ∧ 2*c ≤ a+b := by
  have h : 0 ≤ (a+b-2*c)*(a+b+2*c) := by
    have := sq_nonneg (a := a-b)
    have := sq_nonneg (a := d)
    grind
  constructor
  · apply Classical.byContradiction
    intro q
    have := mul_neg_of_pos_of_neg (show 0 < a+b-2*c by grind)
      (show a+b+2*c < 0 by grind)
    grind
  · apply Classical.byContradiction
    intro q
    have := mul_neg_of_pos_of_neg (show 0 < a+b+2*c by grind)
      (show a+b-2*c < 0 by grind)
    grind

/-- A is the squared absolute value of the through coefficient and H
is (self-pairing - 1)/(S+1). The sign follows the gluing determinant. -/
theorem bound (x y u v p q r s A S H sign : R)
    (sig : (0 < S+1 ∧ sign = 1) ∨ (S+1 < 0 ∧ sign = -1))
    (re : x*r-y*s = u*p-v*q) (im : x*s+y*r = u*q+v*p)
    (unit : (1+x+r)^2+(y+s)^2 = A)
    (pairing : S*A + ((1+x)^2+y^2+(1+r)^2+s^2)
      + sign*(u^2+v^2+p^2+q^2) = 1+(S+1)*H) :
    A ≤ H := by
  have pos : 0 ≤ (u^2+v^2)+(p^2+q^2) := by
    have := sq_nonneg (a := u)
    have := sq_nonneg (a := v)
    have := sq_nonneg (a := p)
    have := sq_nonneg (a := q)
    grind
  have norm : (u^2+v^2)*(p^2+q^2) = (x*r+y*s)^2+(x*s-y*r)^2 := by
    calc
      _ = (u*p-v*q)^2+(u*q+v*p)^2 := by grind only
      _ = (x*r-y*s)^2+(x*s+y*r)^2 := by rw [re, im]
      _ = _ := by grind only
  obtain ⟨lo,hi⟩ := cross _ _ _ _ pos norm
  apply Classical.byContradiction
  intro h
  rcases sig with ⟨hp,rfl⟩|⟨hn,rfl⟩
  · have := mul_pos hp (show 0 < A-H by grind)
    grind
  · have := mul_neg_of_pos_of_neg (show 0 < A-H by grind) hn
    grind

end Jones.SingularNorm
