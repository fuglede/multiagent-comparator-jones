import Proofs.ConwayBracket
import Proofs.ConwayRawCrossing
import Proofs.ConwayStability

/-!
Input V is a Laurent expansion in t, possibly with repetitions.
The polynomial equality after t = A^(-4) is coefficientwise.
Calculate the determinant and curvature directly from V.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Laurent
open Tree Connector Assembly

def parity (j : Int) : Int := if j%2 = 0 then 1 else -1
def value (v : Poly) := weight v parity
def firstMoment (v : Poly) := weight v (fun j => parity j * j)
def secondMoment (v : Poly) := weight v (fun j => parity j * j^2)
def curvature (v : Poly) := firstMoment v ^ 2 - value v * secondMoment v

def substitute : Poly → Poly
  | [] => []
  | (a,j)::v => (a,-4*j)::substitute v

def Represents (x y : Expr) (w : Int) (v : Poly) :=
  ∀ n : Int, coeff (jones x y w) n = coeff (substitute v) n

theorem ext_weight {p q : Poly} (h : ∀ n, coeff p n = coeff q n) (f : Int → Int) :
    weight p f = weight q f := by
  have E := vanish (p ++ times (-1) 0 q) f fun n => by
    left
    rw [coeff,weight_add,weight_times]
    simp only [Int.zero_add]
    have := h n; unfold coeff at this; grind
  rw [weight_add,weight_times] at E
  simp only [Int.zero_add] at E
  grind

theorem parity_move (k j : Int) : sign (k-4*j) = sign k * parity j := by
  unfold sign parity
  split <;> split <;> split <;> omega

theorem subst_weight (v : Poly) (w r d : Int) (f : Int → Int) :
    weight (substitute v) (fun n => sign (n+3*w-r)*f (n+3*w-d)) =
    sign (3*w-r) * weight v (fun j => parity j * f (3*w-d-4*j)) := by
  induction v with
  | nil => simp [substitute,weight]
  | cons p v ih =>
    obtain ⟨a,j⟩ := p
    rw [substitute,weight,ih,weight,show -4*j+3*w-r=3*w-r-4*j by omega,
      show -4*j+3*w-d=3*w-d-4*j by omega,parity_move]
    grind

variable {x y : Expr} {w : Int} {v : Poly}

theorem Represents.moment (h : Represents x y w v) (r d : Int) (f : Int → Int) :
    weight (norm r d (closed x y)) f =
    (parity w * sign (3*w-r)) * weight v (fun j => parity j * f (3*w-d-4*j)) := by
  have t := ext_weight h (fun n => sign (n+3*w-r)*f (n+3*w-d))
  rw [jones,weight_times,subst_weight] at t
  have a : (fun k : Int => sign (-3*w+k+3*w-r)*f (-3*w+k+3*w-d)) =
      (fun k => sign (k-r)*f (k-d)) := by
    funext k; rw [show -3*w+k+3*w=k by omega]
  rw [a,← weight_norm] at t
  unfold parity at t ⊢
  split <;> grind

theorem linear (v : Poly) (d : Int) :
    weight v (fun j => parity j * (d-4*j)) = d*value v-4*firstMoment v := by
  unfold value firstMoment
  induction v with
  | nil => simp [weight]
  | cons p v ih =>
    obtain ⟨a,j⟩ := p
    simp only [weight]; grind

theorem quadratic (v : Poly) (d : Int) :
    weight v (fun j => parity j * (d-4*j)^2) =
      d^2*value v-8*d*firstMoment v+16*secondMoment v := by
  unfold value firstMoment secondMoment
  induction v with
  | nil => simp [weight]
  | cons p v ih =>
    obtain ⟨a,j⟩ := p
    simp only [weight]; grind

theorem Represents.invariants (h : Represents x y w v) :
    ((pair x.col y.col).c = (value v:Rat) ∨ (pair x.col y.col).c = -(value v:Rat)) ∧
    K x.col y.col = (curvature v:Rat) := by
  obtain ⟨r,d,p⟩ := closure x y
  have s : parity w * sign (3*w-r) = 1 ∨ parity w * sign (3*w-r) = -1 := by
    have := signs (3*w-r)
    unfold parity; split <;> grind
  have c := h.moment r d (fun _ => 1)
  simp only [Int.mul_one] at c
  have l := h.moment r d id
  simp only [id,linear] at l
  have q := h.moment r d (fun n => n^2)
  rw [quadratic] at q
  change _ = _ * value v at c
  unfold K
  rw [← p.value,moments,c,l,q]
  rcases s with u|u <;> rw [u] <;> simp only [kappa,curvature] <;> grind

theorem Represents.det (h : Represents x y w v) (u : V.UnitVal (value v)) :
    Det x.col y.col := by
  have := h.invariants.1
  unfold Det
  rcases u with e|e <;> rw [e] at this <;> grind

/-- No reduced tree, rational cap, index or score is an input. -/
theorem Represents.bounds (h : Represents x y w v) (u : V.UnitVal (value v))
    (ρ : Marks) (s t : V) :
    ∃ b, ∃ p : Picture b, Trace ρ x y p ∧ b.score.curvature = curvature v ∧
      0 ≤ b.score.level ∧ 48*b.score.level ≤ curvature v ∧ curvature v ≤ 288*b.score.level ∧
      (b.score.level = 0 ↔ b.trivial) ∧ (b.score.level = 1 → first b) ∧
      (curvature v = 48*b.score.level → sharp b) ∧
      ∃ c, p.Words s t c ∧ 2*c ≤ 63*b.score.level ∧ 24*c ≤ 5*curvature v ∧
        (24*c = 5*curvature v → sharp b) ∧
        ∃ d, (Stability.reduce p).Words s t d ∧
          4*d ≤ 5*(curvature v - 48*b.score.level) ∧ 4*d ≤ 5*curvature v - 24*c := by
  obtain ⟨b,p,r,e,⟨a,l,g⟩,j,k,f,_⟩ := crossing x y ρ s t (h.det u)
  have E := Rat.intCast_inj.mp (e.trans h.invariants.2)
  obtain ⟨v',c,m,n⟩ := p.draw s t
  obtain ⟨_,i,o,_,_,_,q⟩ := paper _ v'
  rw [← E]
  exact ⟨b,p,r,rfl,a,l,g,j,k,f,c,m,by omega,by omega,fun t => q (by omega),
    Stability.deficits s t p c n⟩

theorem Represents.below (h : Represents x y w v) (u : V.UnitVal (value v))
    (b : y.box) (k : curvature v < 48) : Clear x y.vec := by
  apply detection x y b (h.det u)
  rw [h.invariants.2]
  have g := Rat.intCast_lt_intCast.mpr k
  simpa using g

end Laurent

end Jones.Arborescent.Raw
