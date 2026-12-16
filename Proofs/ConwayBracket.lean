import Proofs.ConwayLaurentPhase

/-!
The Kauffman bracket in A. The defining operations use only crossing
smoothings, the loop value and planar matching composition. We prove
the phase convention and the three coefficient identities by induction.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Laurent
abbrev Pairing := Poly × Poly
def loop : Poly := [(-1,2),(-1,-2)]
def compose (p q : Pairing) : Pairing :=
  (product p.1 q.1, (product p.1 q.2 ++ product p.2 q.1) ++ product loop (product p.2 q.2))
def positive : Pairing := ([(1,-1)],[(1,1)])
def negative : Pairing := ([(1,1)],[(1,-1)])

def bracket : Expr → Pairing
  | .flat => ([(1,0)],[])
  | .turn d => ((bracket d).2,(bracket d).1)
  | .down d => compose positive (bracket d)
  | .back d => compose negative (bracket d)
  | .sum x y => compose (bracket x) (bracket y)

def numerator (p : Pairing) := p.2 ++ product loop p.1
def closed (x z : Expr) := numerator (compose (bracket x) (bracket z))

def Present (p : Pairing) (x : C) := ∃ r d, Good p.1 r d x.a ∧ Good p.2 (r+2) d x.b

theorem loop_rule : Good loop (-2) 0 ⟨0,1,0⟩ :=
  ⟨by simp [Support,loop] <;> decide,by apply eqJ <;> decide +kernel⟩

theorem cross_pos : Present positive (D H) := by
  refine ⟨-1,1,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals first | (apply eqJ <;> decide +kernel) | (simp [Support,positive] <;> decide)

theorem cross_neg : Present negative (B H) := by
  refine ⟨1,-1,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals first | (apply eqJ <;> decide +kernel) | (simp [Support,negative] <;> decide)

variable {p q : Pairing} {x y : C}

theorem Present.sum (h : Present p x) (k : Present q y) :
    Present (compose p q) (join x y) := by
  obtain ⟨r,d,a,b⟩ := h
  obtain ⟨s,e,c,f⟩ := k
  have t := a.prod f
  have w := b.prod c
  have u := loop_rule.prod (b.prod f)
  rw [show r+(s+2)=r+s+2 by omega] at t
  rw [show r+2+s=r+s+2 by omega] at w
  rw [show -2+(r+2+(s+2))=r+s+2 by omega,Int.zero_add] at u
  have eq (z : J) : mul ⟨0,1,0⟩ z = shift z := by
    apply eqJ <;> simp only [mul,shift] <;> grind
  rw [eq] at u
  exact ⟨r+s,d+e,a.prod c,(t.plus w).plus u⟩

theorem Present.turn (h : Present p x) : Present (p.2,p.1) (S x) := by
  obtain ⟨r,d,a,b⟩ := h
  exact ⟨r+2,d,b,by rw [show r+2+2=r+4 by omega]; exact a.flip⟩

theorem column (x : Expr) : Present (bracket x) x.col := by
  induction x with
  | flat =>
    refine ⟨0,0,⟨?_,?_⟩,⟨?_,?_⟩⟩
    all_goals first | (apply eqJ <;> decide +kernel) | (simp [Support,bracket] <;> decide)
  | turn _ i => exact i.turn
  | down x i =>
    have t := cross_pos.sum i
    rw [add_D,addH] at t
    exact t
  | back x i =>
    have t := cross_neg.sum i
    rw [add_B,addH] at t
    exact t
  | sum _ _ i j => exact i.sum j

theorem closure (x z : Expr) : ∃ r d, Good (closed x z) r d (pair x.col z.col) := by
  obtain ⟨r,d,a,b⟩ := (column x).sum (column z)
  have f := loop_rule.flip.prod a
  rw [show -2+4+r=r+2 by omega,Int.zero_add] at f
  have eq (z : J) : mul (neg ⟨0,1,0⟩) z = neg (shift z) := by
    apply eqJ <;> simp only [mul,shift,neg] <;> grind
  rw [eq] at f
  exact ⟨_,_,b.plus f⟩

theorem detect (x z : Expr) (b : z.box) (a k : Int) (s : a = 1 ∨ a = -1)
    (h : ∀ n, coeff (closed x z) n = if n = k then a else 0) : Clear x z.vec := by
  obtain ⟨_,_,g⟩ := closure x z
  have t := g.monomial a k s h
  apply detection x z b t.1
  unfold K
  rw [t.2]
  decide +kernel

/-- Writhe normalization, still in the variable A. -/
def jones (x z : Expr) (w : Int) := times (if w%2 = 0 then 1 else -1) (-3*w) (closed x z)

/-- The only assumptions are a rational closing word and equality of
all coefficients of the writhe-normalized polynomial with 1. -/
theorem jones_one (x z : Expr) (b : z.box) (w : Int)
    (h : ∀ n, coeff (jones x z w) n = if n = 0 then 1 else 0) : Clear x z.vec := by
  let a := if w%2 = 0 then (1:Int) else -1
  have u : a = 1 ∨ a = -1 := by unfold a; split <;> simp
  apply detect x z b a (3*w) u
  intro n
  have t := h (n-3*w)
  unfold coeff jones at t
  rw [weight_times] at t
  have E : (fun k : Int => if -3*w+k = n-3*w then (1:Int) else 0) =
      (fun k => if k = n then 1 else 0) := by
    funext k; split <;> split <;> omega
  rw [E] at t
  change a * coeff (closed x z) n = _ at t
  grind

end Laurent

end Jones.Arborescent.Raw
