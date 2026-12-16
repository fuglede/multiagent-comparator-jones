import Proofs.SeifertWheels
import Proofs.ConwayEdge

/-!
# Calibrating the connected LMO coefficient

The hypotheses of 'Params.triple' are the two S³ values, a single instance
of the published splice law, and the degree-two Alexander identities for
the two actual cores. None prescribe an LMO value at a three-fibre space.
-/
namespace Jones.Arborescent.LMO
open Lean.Grind

/-- Symmetric substitution t = exp(h), through h², for even series with
constant coefficient one. This is the coefficient of sinh(nh/2)/(nh/2). -/
def sinh2 (n : Rat) : Rat := n^2/24

/-- The two annuli of winding numbers a,b give the symmetric Alexander
identity Δ S_a S_b = S_(ab) S_1, with S_n = sinh(nh/2)/(nh/2). -/
def Fox (a b x : Rat) : Prop :=
  x+sinh2 a+sinh2 b = sinh2 (a*b)+sinh2 1

theorem fox_eq {a b x : Rat} (h : Fox a b x) :
    24*x = (a^2-1)*(b^2-1) := by
  simp only [Fox,sinh2] at h
  grind


/-- The centred geometric sum of a terms with step b at t=exp(h).
Returned entries are the coefficients through h², not derivatives. -/
def geometric (a b : Nat) : Rat × Rat × Rat :=
  (List.range a).foldl (fun (t,l,q) (i : Nat) =>
    let u : Rat := ((2*(i:Rat) - (a:Rat)+1)*(b:Rat))/2
    (t+1,l+u,q+u^2/2)) (0,0,0)

/-- Quotient of the two centred geometric sums from the Fox derivative
of u^a v^(-b). This computes the actual jets, independently of m. -/
def fromFox (a b : Nat) : Rat :=
  let n := geometric a b
  let d := geometric a 1
  (n.2.2-d.2.2)/d.1

theorem fox_jets :
    geometric 2 3 = (2,0,9/4) ∧ geometric 2 1 = (2,0,1/4) ∧
    geometric 5 7 = (5,0,245) ∧ geometric 5 1 = (5,0,5) ∧
    fromFox 2 3 = 1 ∧ fromFox 5 7 = 48 ∧
    Fox 2 3 (fromFox 2 3) ∧ Fox 5 7 (fromFox 5 7) := by
  unfold Fox
  decide +kernel

/-- Check the columns *before* any LMO calculation, including both
rational replacement denominators and the sign of the determinant. -/
theorem four_boxes :
    let a : V := ⟨2,-1⟩
    let b : V := ⟨3,1⟩
    let c : V := ⟨5,3⟩
    let d : V := ⟨7,-3⟩
    a.sum b = ⟨6,-1⟩ ∧ c.sum d = ⟨35,6⟩ ∧ (a.sum b).pair (c.sum d) = 1 := by
  decide +kernel

/-- The Massuyeau–Moussard correction for λ₂ in derivative coordinates. -/
def Standard (whole left right dx dy : Rat) :=
  whole/2 = left/2 + right/2 + dx*dy/8

theorem correction (whole left right x y : Rat)
    (h : Standard whole left right (2*x) (2*y)) :
    whole-left-right = x*y := by
  unfold Standard at h
  grind

namespace Params

def count (qs : List Rat) := qs.prod^2*(u qs^2 - v qs) - 2

theorem count_rule (p : Params) (qs : List Rat)
    (a : p.alpha = p.beta) (c : p.C = -2*p.alpha) :
    p.seifert qs = count qs * p.alpha := by
  rw [closed_form,← a,c,count]; grind

theorem calibration_counts :
    count [2,3,5,7] = 194688 ∧ count [2,3,35] = 58752 ∧ count [6,5,7] = 80640 := by
  decide +kernel

theorem calibrated (p : Params) (x y : Rat) (s : p.seifert [2,3] = 0)
    (t : p.seifert [5,7] = 0) (fx : Fox 2 3 x) (fy : Fox 5 7 y)
    (cut : Standard (p.seifert [2,3,5,7]) (p.seifert [2,3,35]) (p.seifert [6,5,7])
        (2*x) (2*y)) :
    p.alpha = 1/1152 ∧ p.beta = 1/1152 ∧ p.C = -1/576 := by
  obtain ⟨a,c⟩ := p.lens s t
  have hx := fox_eq fx
  have hy := fox_eq fy
  have e := correction _ _ _ _ _ cut
  obtain ⟨n,l,r⟩ := calibration_counts
  rw [p.count_rule _ a c,p.count_rule _ a c,p.count_rule _ a c,n,l,r] at e
  have xx : x = 1 := by grind
  have yy : y = 48 := by grind
  rw [xx,yy] at e
  grind

private theorem product_poly (a b c u v w : Rat)
    (x : a*u = 1) (y : b*v = 1) (z : c*w = 1) :
    a*b*c*((-1+u+v+w)^2 - (-1+u^2+v^2+w^2))-2 =
      2*(a-1)*(b-1)*(c-1) := by
  grind

private theorem square_inv (a : Rat) (ha : a ≠ 0) : a^2*(1/a^2) = 1 := by
  have h : a^2 ≠ 0 := by grind
  grind

theorem count_three (a b c : Rat) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    count [a,b,c] = 2*(a^2-1)*(b^2-1)*(c^2-1) := by
  have e := product_poly _ _ _ _ _ _ (square_inv a ha) (square_inv b hb) (square_inv c hc)
  simp only [count,List.prod_cons,List.prod_nil,u,v]
  grind

/-- The full universal triple computation, leaving theta phase and
Euler sign arbitrary. It uses no numerical value of a wheel contraction. -/
theorem triple (p : Params) (x y : Rat) (s : p.seifert [2,3] = 0)
    (t : p.seifert [5,7] = 0) (fx : Fox 2 3 x) (fy : Fox 5 7 y)
    (cut : Standard (p.seifert [2,3,5,7]) (p.seifert [2,3,35]) (p.seifert [6,5,7])
        (2*x) (2*y))
    (a b c phase e : Rat) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (he : e^2 = (a*b*c)^2) :
    p.value phase e [a,b,c] = (a^2-1)*(b^2-1)*(c^2-1)/576 := by
  obtain ⟨ab,hC⟩ := p.lens s t
  have h := (p.calibrated x y s t fx fy cut).1
  have ee : e^2 = ([a,b,c] : List Rat).prod^2 := by
    simp only [List.prod_cons,List.prod_nil]; grind
  rw [forget_sign _ _ _ _ ee,p.count_rule _ ab hC,count_three a b c ha hb hc,h]
  grind

/-- The calibration with the two Alexander entries computed rather
than supplied as hypotheses. Only the two lens identities and the
standard splicing identity are required of the wheel evaluation. -/
theorem normalized (p : Params) (s : p.seifert [2,3] = 0)
    (t : p.seifert [5,7] = 0)
    (cut : Standard (p.seifert [2,3,5,7]) (p.seifert [2,3,35]) (p.seifert [6,5,7])
        (2*fromFox 2 3) (2*fromFox 5 7))
    (a b c phase e : Rat) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (he : e^2 = (a*b*c)^2) :
    p.value phase e [a,b,c] = (a^2-1)*(b^2-1)*(c^2-1)/576 := by
  obtain ⟨_,_,_,_,_,_,fx,fy⟩ := fox_jets
  exact p.triple _ _ s t fx fy cut a b c phase e ha hb hc he

end Params
end Jones.Arborescent.LMO
