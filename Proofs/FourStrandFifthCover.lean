/-!
# A covering estimate for the fifth-root representation of four-braids

See notes/four-strand-fifth-axis.md. The geometry supplies a tetrahedron
of unit vectors and four comparisons with a nearest orbit point.
This file proves the resulting covering bound over an ordered ring.
-/

namespace Jones.TL₄.FifthRoot
open Lean.Grind Std
open Lean.Grind.OrderedRing

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem radial (m z : R) (hm : 0 ≤ m)
    (bound : 1809 - 382*z + 382*z^2 ≤ 2000*m^2) :
    2050 - 152*z < 2164*m := by
  apply Classical.byContradiction
  intro bad
  have := mul_nonneg (show 0 ≤ 2050-152*z-2164*m by grind)
    (show 0 ≤ 2050-152*z+2164*m by grind)
  have := sq_nonneg (a := 6*z-1)
  have := sq_nonneg (a := z)
  grind

/-- Average the distance comparisons. The two losses come from the
tetrahedral Gram matrix and the plane perpendicular to the complex line. -/
theorem covering_bound (t m z K s : R) (ht : t ≤ 1) (hm : 0 ≤ m) (hz : 0 ≤ z)
    (hk : 1082 ≤ 1000*K)
    (rad : 1809 - 382*z + 382*z^2 ≤ 2000*m^2)
    (loss : 100*s ≤ 100 - 19*z)
    (avg : 0 ≤ 1 - 2*K*t*m + t^2*s) :
    5*t < 4 := by
  apply Classical.byContradiction
  intro bad
  have lo : 0 ≤ 5*t-4 := by grind
  have pos : 0 < t := by grind
  have := mul_pos pos (show 0 < 2164*m-2050+152*z from by
    have := radial m z hm rad
    grind)
  have := mul_nonneg lo (show 0 ≤ 5-4*t by grind)
  have := mul_nonneg (mul_nonneg lo (show 0 ≤ t by grind)) hz
  have := mul_nonneg (sq_nonneg (a := t)) (show 0 ≤ 100-19*z-100*s by grind)
  have := mul_nonneg (show 0 ≤ 1000*K-1082 by grind)
    (mul_nonneg (show 0 ≤ t by grind) hm)
  grind

private theorem radius (a b c d g m : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (total : a+b+c+d = 1) (hg : 809 ≤ 1000*g)
    (norm : m^2 = g + (1-g)*(a^2+b^2+c^2+d^2)) :
    1809 - 382*(c+d) + 382*(c+d)^2 ≤ 2000*m^2 := by
  have upper : 0 ≤ 1-(a^2+b^2+c^2+d^2) := by
    have := mul_nonneg ha (show 0 ≤ 1-a by grind)
    have := mul_nonneg hb (show 0 ≤ 1-b by grind)
    have := mul_nonneg hc (show 0 ≤ 1-c by grind)
    have := mul_nonneg hd (show 0 ≤ 1-d by grind)
    grind
  have := mul_nonneg upper (show 0 ≤ 1000*g-809 by grind)
  have := sq_nonneg (a := a-b)
  have := sq_nonneg (a := c-d)
  have eq : 2000*m^2 = 1809 - 382*(c+d) + 382*(c+d)^2 +
      2*((1-(a^2+b^2+c^2+d^2))*(1000*g-809)) +
      191*((a-b)^2+(c-d)^2) := by grind
  rw [eq]
  grind

private theorem weighted (a b c d x y z u g : R)
    (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (hd : 0 ≤ d)
    (hg : 100*g ≤ 81)
    (s : 1 - g ≤ x^2+y^2+z^2+u^2) :
    19*d ≤ 100*(a*x^2+b*y^2+c*z^2+d*u^2) := by
  have := mul_nonneg (show 0 ≤ a-d by grind) (sq_nonneg (a := x))
  have := mul_nonneg (show 0 ≤ b-d by grind) (sq_nonneg (a := y))
  have := mul_nonneg (show 0 ≤ c-d by grind) (sq_nonneg (a := z))
  have := mul_nonneg hd (show 0 ≤ 100*(x^2+y^2+z^2+u^2)-19 by grind)
  grind

/-- Four nearest-point inequalities force the radial parameter of the
negative line below 4/5. Here a,b,c,d are ordered barycentric coordinates,
p the real projections on the chosen direction, s the squared complex
projections, and x,y the two transverse real projections. The first
transverse direction is chosen perpendicular to the last vertex. -/
theorem tetrahedron_cover
    (t K m g a b c d p₁ p₂ p₃ p₄ s₁ s₂ s₃ s₄ x₁ x₂ x₃ y₁ y₂ y₃ y₄ : R)
    (ht : t ≤ 1) (hm : 0 ≤ m) (hk : 1082 ≤ 1000*K)
    (hg : 809 ≤ 1000*g) (gu : 100*g ≤ 81)
    (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (hd : 0 ≤ d)
    (total : a+b+c+d = 1)
    (norm : m^2 = g + (1-g)*(a^2+b^2+c^2+d^2))
    (proj : a*p₁+b*p₂+c*p₃+d*p₄ = m)
    (hx : 1-g ≤ x₁^2+x₂^2+x₃^2)
    (hy : 1-g ≤ y₁^2+y₂^2+y₃^2+y₄^2)
    (u₁ : s₁+x₁^2+y₁^2 = 1) (u₂ : s₂+x₂^2+y₂^2 = 1)
    (u₃ : s₃+x₃^2+y₃^2 = 1) (u₄ : s₄+y₄^2 = 1)
    (h₁ : 0 ≤ 1-2*K*t*p₁+t^2*s₁) (h₂ : 0 ≤ 1-2*K*t*p₂+t^2*s₂)
    (h₃ : 0 ≤ 1-2*K*t*p₃+t^2*s₃) (h₄ : 0 ≤ 1-2*K*t*p₄+t^2*s₄) :
    5*t < 4 := by
  have ha : 0 ≤ a := by grind
  have hb : 0 ≤ b := by grind
  have hc : 0 ≤ c := by grind
  refine covering_bound t m (c+d) K (a*s₁+b*s₂+c*s₃+d*s₄) ht hm (by grind) hk
    (radius a b c d g m ha hb hc hd total hg norm) ?_ ?_
  · have wx := weighted a b c c x₁ x₂ x₃ 0 g ab bc (by grind) hc gu (by grind)
    have wy := weighted a b c d y₁ y₂ y₃ y₄ g ab bc cd hd gu hy
    rw [show a*s₁+b*s₂+c*s₃+d*s₄ =
          1-(a*x₁^2+b*x₂^2+c*x₃^2+c*0^2)-(a*y₁^2+b*y₂^2+c*y₃^2+d*y₄^2) by grind]
    grind
  · have := mul_nonneg ha h₁
    have := mul_nonneg hb h₂
    have := mul_nonneg hc h₃
    have := mul_nonneg hd h₄
    rw [show 1-2*K*t*m+t^2*(a*s₁+b*s₂+c*s₃+d*s₄) =
          a*(1-2*K*t*p₁+t^2*s₁) + b*(1-2*K*t*p₂+t^2*s₂) +
          c*(1-2*K*t*p₃+t^2*s₃) + d*(1-2*K*t*p₄+t^2*s₄) by grind]
    grind

end Jones.TL₄.FifthRoot
