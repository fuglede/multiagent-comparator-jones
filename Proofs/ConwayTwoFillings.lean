import Proofs.SeifertBand
import Proofs.SeifertTensor
import Proofs.ConwayExceptional
import Proofs.ConwayPeripheral

/-!
# Comparing only two fillings

The Jones derivative is read from the actual words at 0 and 2.
The two forms are congruent by the band argument. A common response
coefficient for a single 1/(±2) surgery is eliminated by the explicit
trefoil calculation. This route uses neither a bounded signature
hypothesis nor an infinite family of surgery equations.
-/
namespace Jones.Arborescent.TwoFillings
open Lean.Grind Jones.TL₂.SecondOrder Band

def partner (n : Nat) := Exceptional.minus (rotate (Exceptional.back n horizontal))
def slope (x : Col Rat) (n : Nat) :=
  (pair x (partner n)).l - (pair horizontal (partner n)).l

private theorem boxes :
    (partner 0).a.c = 0 ∧ (partner 0).b.c = 1 ∧
    (partner 2).a.c = 2 ∧ (partner 2).b.c = 1 := by decide +kernel

theorem derivative (x : Col Rat) (a : x.a.c = 1) (b : x.b.c = 0) :
    (pair x (partner 0)).c = 1 ∧ (pair x (partner 2)).c = 1 ∧
    slope x 2 - slope x 0 = f x + 1 := by
  obtain ⟨i,j,k,l⟩ := boxes
  simp only [slope,pair,join,horizontal,add,mul,neg,shift,f,a,b,i,j,k,l]
  grind

/-- External inputs are stated separately. The same offset d appears
because the two even partners induce the same orientation data. The
signature functional is assumed invariant under integral congruence.
The constant gamma incorporates the handedness and Walker convention. -/
structure Input (ι : Type) (x : Col Rat) (alex gamma : Rat) where
  A : Form ι
  B : Form ι
  p : Lattice ι → Int
  s : Int
  even : Even A
  band : Change A B p s
  original : ∃ w, Dual A p w
  changed : ∃ u, Dual B p u
  sig : Form ι → Rat
  invariant : ∀ F G, Congruent F G → sig F = sig G
  d : Rat
  W₀ : Rat
  W₂ : Rat
  mullins₀ : 12*W₀ = 3*sig A - 2*(d + slope x 0)
  mullins₂ : 12*W₂ = 3*sig B - 2*(d + slope x 2)
  surgery : 12*(W₂-W₀) = gamma*alex

theorem difference {ι : Type} {x : Col Rat} {a g : Rat}
    (h : Input ι x a g) (p : x.a.c = 1) (q : x.b.c = 0) :
    h.sig h.A = h.sig h.B ∧ -2*(f x+1) = g*a := by
  have t := h.invariant _ _ (congruent h.even h.band h.original h.changed)
  have := h.mullins₀
  have := h.mullins₂
  have := h.surgery
  have := (derivative x p q).2.2
  exact ⟨t,by grind⟩

abbrev Reference (ι : Type) (g : Rat) := Input ι Exceptional.base (LMO.fromFox 2 3) g

theorem scale {ι : Type} {g : Rat} (h : Reference ι g) : g = -48 := by
  obtain ⟨_,_,_,_,p,q,r,_⟩ := Exceptional.coefficients
  obtain ⟨_,_,_,_,e,_,_⟩ := LMO.fox_jets
  have d := (difference h p q).2
  rw [e] at d
  grind

theorem index {ι ρ : Type} {x : Col Rat} {a g : Rat}
    (h : Input ι x a g) (cal : Reference ρ g) (p : x.a.c = 1) (q : x.b.c = 0) :
    (f x + 1)/2 = 12*a := by
  have := (difference h p q).2
  have := scale cal
  grind

/-- The cut arithmetic and the connected diagram projection in one
statement. L and R are twice the connected coefficients of the caps.
No value of the glued manifold or splice correction is supplied. -/
theorem splice {ι κ ρ : Type} {x y : Col Rat} {a b g : Rat}
    (hx : Input ι x a g) (hy : Input κ (rotate y) b g) (cal : Reference ρ g)
    (p : x.a.c = 1) (q : x.b.c = 0) (r : y.a.c = 0) (s : y.b.c = 1)
    (L R : Rat) :
    let k := kappa (pair x y)
    let u := kappa (pair x vertical)
    let v := kappa (pair horizontal y)
    k-u-v = 288*a*b ∧
    k-288*LMO.Tensor.spliceL L R a b = (u-288*L)+(v-288*R) := by
  have h := index hx cal p q
  have j := index hy cal s (by simp [rotate,neg,r])
  rw [f_rotate] at j
  have e : f x+1 = 24*a := by grind
  have t : f y+1 = 24*b := by grind
  have c := cut x y p q r s
  rw [e,t] at c
  rw [(LMO.Tensor.splice L R a b).1]
  dsimp only
  grind

end Jones.Arborescent.TwoFillings
