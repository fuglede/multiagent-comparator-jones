import Proofs.TangleSecondOrder

/-!
# Determinant-one rational fillings

See notes/jones-rational-fillings.md. The variable n is the first
entry of the filling column at s = 0. Rationality supplies f = -1
and the numerator closure of the filling has zero curvature.
-/

namespace Jones.TL₂.SecondOrder
open Lean.Grind Std
open Lean.Grind.OrderedRing

section Formula
variable {R : Type} [CommRing R]

def linear (x : Col R) := 2*(x.a.l*x.b.l-x.b.q)

theorem index (x : Col R) (ha : x.a.c = 1) (hb : x.b.c = 0) :
    f x + 1 = 2*x.b.l := by
  simp only [f,ha,hb]
  grind

/-- No need to construct the continued fraction of the filling. -/
theorem filling (x y : Col R) (ha : x.a.c = 1) (hb : x.b.c = 0)
    (hd : y.b.c = 1) (hr : f y = -1) (hu : kappa (pair horizontal y) = 0) :
    kappa (pair x y) = kappa (pair x vertical) + linear x*y.a.c +
      x.b.l*(x.b.l-1)*y.a.c^2 := by
  simp only [kappa,pair,join,horizontal,vertical,add,neg,mul,shift,linear,f,ha,hb,hd] at *
  have := congrArg (fun z => x.b.l*z) hr
  grind

end Formula

/-- A minimum certificate on the integer lattice. The parameter is
translated to put the proposed minimizer at zero. -/
theorem minimum (a b n : Int) (lo : -a ≤ b) (hi : b ≤ a) : 0 ≤ a*n^2+b*n := by
  have ha : 0 ≤ a := by omega
  by_cases hn : 0 < n
  · have := Int.mul_nonneg (show 0 ≤ a+b by omega) (show 0 ≤ n by omega)
    have := Int.mul_nonneg ha (Int.mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ n by omega))
    grind
  · by_cases hz : n = 0
    · subst n; simp
    have := Int.mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ -n by omega)
    have := Int.mul_nonneg ha (Int.mul_nonneg (show 0 ≤ -n-1 by omega) (show 0 ≤ -n by omega))
    grind

theorem bridge_bound (n : Int) : 360 ≤ 360 + 1920*n + 48*(48-1)*n^2 := by
  have := minimum 2256 1920 n (by decide) (by decide)
  grind

end Jones.TL₂.SecondOrder
