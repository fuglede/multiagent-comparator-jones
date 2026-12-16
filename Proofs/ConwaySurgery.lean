import Proofs.SeifertCalibration
import Proofs.TangleSecondOrder

/-!
# Comparing the Jones and surgery slopes with bounded signatures

All signature and surgery inputs are stated explicitly. The response of
the covering invariant to surgery is allowed to be an arbitrary function
common to both exteriors. The trefoil fixes the sign and scale without
any choice of orientation for the lifted basis.
-/
namespace Jones.Arborescent.Surgery
open Lean.Grind Jones.TL₂.SecondOrder

/-- Each filling slope generates H₁ of the exterior. In fact three
absolute determinant values suffice to identify the longitude. -/
theorem longitude (u v : Int) (h : ∀ n : Int, u+n*v = 1 ∨ u+n*v = -1) :
    (u = 1 ∨ u = -1) ∧ v = 0 := by
  have a := h 0
  have b := h 1
  have c := h (-1)
  omega

/-- Raw quotient G for the 1/n line, through degree two.
The last jet represents (1+s²)(exp(n h)-1)/s. Its quadratic term
is immaterial since the second tangle entry has zero constant. -/
def ratio (x : Col Rat) (n r : Rat) : Jet Rat :=
  add (add x.a (shift x.b)) (mul x.b ⟨n,n^2/2,r⟩)

theorem filling (x : Col Rat) (ha : x.a.c = 1) (hb : x.b.c = 0) (n r : Rat) :
    let m := (f x + 1)/2
    (ratio x n r).c = 1 ∧ (ratio x n r).l = x.a.l+n*m ∧
    kappa (ratio x n r) =
      x.a.l^2 - 2*(x.a.q+m) + 2*(x.a.l*m-x.b.q)*n + m*(m-1)*n^2 := by
  simp only [f,ratio,add,shift,mul,kappa,ha,hb]
  grind

/-- Use only n even, parametrized as 2j. The integer d absorbs the
fixed writhe correction. In Walker coordinates after clearing 12,
the surgery response g(j) has coefficient a = Δ''(1)/2. -/
def Line (g : Int → Int) (m a : Int) : Prop :=
  ∃ d c B : Int, ∀ j : Int, ∃ σ : Int,
    -B ≤ σ ∧ σ ≤ B ∧ 3*σ - 2*(d + 2*j*m) = c + a*g j

private theorem rigid (d B : Int) (h : ∀ j : Int, j*d ≤ B) : d = 0 := by
  have hb := h 0
  by_cases hp : 0 < d
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega)
      (show 0 ≤ B+1 by omega)
    have := h (B+1)
    grind
  by_cases hn : d < 0
  · have := Int.mul_le_mul_of_nonneg_left (show d ≤ -1 by omega)
      (show 0 ≤ B+1 by omega)
    have := h (-(B+1))
    grind
  omega

/-- Eliminate the common function g by comparing with the trefoil line. -/
theorem index (g : Int → Int) (m a : Int) (h : Line g m a) (cal : Line g 12 1) :
    m = 12*a := by
  obtain ⟨d,c,B,h⟩ := h
  obtain ⟨e,k,D,t⟩ := cal
  have eq := rigid (4*(m-12*a)) (3*B+3*(a.natAbs:Int)*D-2*d-c+a*(2*e+k)) (by
    intro j
    obtain ⟨s,_,s1,hs⟩ := h j
    obtain ⟨r,r0,r1,hr⟩ := t j
    have q : -a*r ≤ (a.natAbs:Int)*D := by
      by_cases pos : 0 ≤ a
      · have : (a.natAbs:Int) = a := by omega
        rw [this]
        have := Int.mul_le_mul_of_nonneg_left r0 pos
        grind
      · have : (a.natAbs:Int) = -a := by omega
        rw [this]
        exact Int.mul_le_mul_of_nonneg_left r1 (by omega)
    have := congrArg (fun x => a*x) hr
    grind)
  omega

/-- Specializing the tangle sum at the calibrating pair of rational
slopes gives 12, independently of their higher coefficients. -/
theorem calibration (x y : Col Rat) (hx : f x = -1) (hy : f y = -1)
    (qx : x.a.c = 2) (qy : y.a.c = 3) :
    (f (join x y) + 1)/2 = 12 ∧ LMO.fromFox 2 3 = 1 := by
  rw [f_join,hx,hy,qx,qy]
  decide +kernel

/-- The factor 288 and the additive difference, using the existing
jet cut lemma, the two bounded slope equations and the published
standard splice identity (whole, left, right are twice λ₂). -/
theorem splice (x y : Col Rat)
    (ha : x.a.c = 1) (hb : x.b.c = 0) (hc : y.a.c = 0) (hd : y.b.c = 1)
    (g : Int → Int) (mx my ax ay : Int)
    (ix : f x + 1 = 2*(mx:Rat)) (iy : f y + 1 = 2*(my:Rat))
    (sx : Line g mx ax) (sy : Line g my ay) (cal : Line g 12 1)
    (whole left right : Rat)
    (mm : LMO.Standard whole left right (2*(ax:Rat)) (2*(ay:Rat))) :
    let K := kappa (pair x y)
    let X := kappa (pair x vertical)
    let Y := kappa (pair horizontal y)
    K-X-Y = 288*(ax:Rat)*(ay:Rat) ∧
    K-288*whole = (X-288*left)+(Y-288*right) := by
  have cutJet := cut x y ha hb hc hd
  rw [ix,iy,index g mx ax sx cal,index g my ay sy cal] at cutJet
  have := LMO.correction _ _ _ _ _ mm
  dsimp only
  grind

end Jones.Arborescent.Surgery
