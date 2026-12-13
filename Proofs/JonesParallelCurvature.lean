import Proofs.TangleFillings

/-!
# Ordinary Jones curvature after inserting knotted parallels

The determinant column, finite-type calculation and symmetric determinant
representation are inputs, as described in notes/jones-parallel-curvature.md.
-/

namespace Jones.TL₂.SecondOrder
open Lean.Grind

section Formula
variable {R : Type} [CommRing R]

def parallel (m w : R) : Col R := ⟨⟨1,0,-m⟩, ⟨0,m,w⟩⟩

theorem parallel_change (m w : R) (y : Col R) (hd : y.b.c = 1) :
    kappa (pair (parallel m w) y) - kappa (pair horizontal y) =
      m*(m-1)*y.a.c^2 - 2*w*y.a.c + m*(f y+1) := by
  simp only [kappa,pair,join,horizontal,parallel,add,neg,mul,shift,f,hd]
  grind

/-- Entries of a two-hole evaluation are (1,n), (p,r).
At the second hole the two classical columns in the gluing
convention are (p,1) and (r,n). -/
theorem parallel_index_change (p a b n r m : R) :
    (2*(p*(b+m*n)-(a+m*r))-p*p-1) - (2*(p*b-a)-p*p-1)
      = 2*m*(p*n-r) := by
  grind

theorem rayleigh (a b c d : R) :
    b*c-a*d = (-a)*d-b*(-c) ∧ b*c-a*d = d*(-a)-c*(-b) := by
  grind

theorem symmetric_response (l n p r : R) (h : r = n*p-l*l) :
    n*p-r = l*l := by grind

theorem parallel_quotient (s b c d : R) :
    (1-s*b)*d+b*c+s*(b*d-(1-s*b)*c) - (d-s*c) =
      (1+s*s)*b*c := by
  grind

end Formula

/-- Strict positivity away from n = 0, including both signs of n.
It suffices for the linear coefficient to be one below the quadratic
coefficient in absolute value. -/
theorem parallel_strict (m w n f : Int) (hm : 0 < m)
    (lo : -(m*(m-1)) < 2*w) (hi : 2*w < m*(m-1)) (hf : -1 ≤ f) :
    0 ≤ m*(m-1)*n^2-2*w*n+m*(f+1) ∧
    (m*(m-1)*n^2-2*w*n+m*(f+1) = 0 → n = 0 ∧ f = -1) := by
  have ha := minimum (m*(m-1)-1) (-(2*w)) n (by omega) (by omega)
  have he : m*(m-1)*n^2-2*w*n+m*(f+1) =
      ((m*(m-1)-1)*n^2+ -(2*w)*n) + n^2 + m*(f+1) := by grind
  have hb : 0 ≤ n^2 := by
    by_cases h : 0 ≤ n
    · have := Int.mul_nonneg h h
      grind
    · have := Int.mul_nonneg (show 0 ≤ -n by omega) (show 0 ≤ -n by omega)
      grind
  have hc := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ f+1 by omega)
  refine ⟨by omega, fun h => ?_⟩
  have hn : n^2 = 0 := by omega
  have hd : n*n = 0 := by grind
  have ht := Int.mul_eq_zero.mp hd
  have hu := Int.mul_eq_zero.mp (show m*(f+1) = 0 by omega)
  omega

end Jones.TL₂.SecondOrder
