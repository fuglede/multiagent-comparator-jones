import Init.Grind

/-!
# Vary the rational summand as well as the handcuff attachment

See notes/jones-handcuff-attachments.md. The affine action and the bounds
on rational tangle data are inputs.
-/

namespace Jones.HandcuffAttachments
open Lean.Grind Std Lean.Grind.OrderedRing

section Algebra
variable {R : Type} [CommRing R]

def norm (a b : R) := a*a+b*b
def area (a b c d : R) := -(a*a+b*b)-(a*c+b*d)

theorem product (a b c d x y z w : R) :
    area (a*x-b*y) (a*y+b*x) (a*z-b*w+c*x-d*y) (a*w+b*z+c*y+d*x) =
      norm a b * area x y z w - (a*c+b*d)*norm x y := by
  unfold area norm
  grind

/-- Under a diagonal perturbation u, the divided difference changes
by a term involving the ordinary difference of its two multipliers. -/
theorem perturb (h b c v l : R) :
    b*(1+v) - (b-h*c)*(1+v-h*l) = h*(c+c*v+b*l-h*c*l) := by
  grind

/-- The first variation of the affine slope functional. -/
theorem linearize (j p q b c v l z : R)
    (base : p*b-j*q*(b+c)+j*q*z = 0) :
    p*(b*v)-j*q*(b*v+(c*v+b*l)) = -(j*q*(z*v+b*l)) := by
  have := congrArg (fun a => a*v) base
  grind

end Algebra

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Divide the area bound by the nonzero rational norm x first.
s is the absolute real dot product of the given Gaussian pair. -/
theorem area_bound {n x q s : R} (hs : 0 ≤ s)
    (lo : 9*q ≤ 20*x) (hi : 10*s*x ≤ 19*n*(n+1)) :
    9*s*q ≤ 38*n*(n+1) := by
  have := mul_le_mul_of_nonneg_left lo hs
  grind

theorem unit_case {x s : R} (hx : 1 ≤ x) (hi : 10*s*x ≤ 19*1*(1+1))
    (res : s = 0 ∨ 4 ≤ s) : s = 0 := by
  rcases res with h|h
  · exact h
  · have := mul_le_mul_of_nonneg_left hx (show 0 ≤ s by grind)
    grind

theorem jet_bound {v l q x z : R}
    (hv : 0 ≤ v) (hl : 0 ≤ l) (lo : 9*q ≤ 20*x)
    (hi : 10*z ≤ 19) (eq : x*l = z*v) : 9*q*l ≤ 38*v := by
  have := mul_le_mul_of_nonneg_right lo hl
  have := mul_le_mul_of_nonneg_right hi hv
  grind

/-- Outward degree test in a nonintegral slope, after m twists.
For an A-adequate diagram, k is the count of negative crossings and
p is the untwisted outward degree of the normalized third color. -/
theorem adequate (k p a : Int) (hk : 0 ≤ k)
    (tie : (0 = p+8*a ∧ 2*p+4*k+24*a-1 ≤ 0) ∨
      (0 = 2*p+4*k+24*a-1 ∧ p+8*a ≤ 0) ∨
      (p+8*a = 2*p+4*k+24*a-1 ∧ 0 ≤ p+8*a))
    (pos : k = 0 → ∃ g : Int, 1 ≤ g ∧ p = -2*g) :
    a < 0 ∧ 0 < k := by
  have : k ≠ 0 := by
    intro h
    obtain ⟨g, hg, hp⟩ := pos h
    omega
  omega

end Jones.HandcuffAttachments
