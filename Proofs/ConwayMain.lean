import Proofs.ConwayFraming

/-!
Global results in the Conway expression and marked forest models.
The cost in the equivalence below is the charged drawing budget.
Geometric minimum crossing number is not defined in this development.
-/
namespace Jones.Arborescent
open Lean.Grind Tree Connector Assembly

namespace Connector
theorem pin_back {v : Vertex} (h : v.Valid) (e : Poincare v) :
    v.l = 1 ∧ v.a+v.b+v.c = 10 := by
  have t := h.level
  unfold Poincare at e
  have r : (v.a^2-1)*(v.b^2-1)*(v.c^2-1) = 576 := by
    obtain ⟨a,b,c⟩ := e
    rcases a with i|i|i <;> rcases b with j|j|j <;> rcases c with k|k|k <;>
      first | omega | (rw [i,j,k]; decide)
  omega

theorem trefoil_back {x : Branch} (h : x.valid) (e : trefoil x) :
    x.tally.level = 0 ∧ x.index = 1 := by
  cases x with
  | leaf => exact False.elim e
  | node v l r =>
    obtain ⟨rfl,rfl,a,b⟩ := e
    have t := h.1.level
    have u := h.1.hA
    have g : v.l = 0 := by rw [a] at t; simp at t; omega
    have j : v.A = 1 := by
      rcases b with ⟨b,c⟩|⟨b,c⟩ <;> rw [b,c] at u <;> simp at u <;> omega
    simp [Branch.tally,Branch.index,Score.zero,Score.add,Score.paths,
      Vertex.across,Vertex.out,g,j]

theorem first_iff {t : Presentation} (h : t.valid) : t.score.level = 1 ↔ first t := by
  refine ⟨level_one h,?_⟩
  intro u
  induction t with
  | empty => exact False.elim u
  | single v => exact (pin_back h.1 u).1
  | split x y =>
    obtain ⟨a,b⟩ := trefoil_back h.1 u.1
    obtain ⟨c,d⟩ := trefoil_back h.2.1 u.2
    simp [Presentation.score,Branch.close,Score.add,Score.paths,a,b,c,d]
  | sum x y i j =>
    simp only [Presentation.score,Score.add]
    rcases u with ⟨a,b⟩|⟨a,b⟩
    · rw [i h.1 a,(y.bounds h.2).2.2.2.1.mpr b]; rfl
    · rw [(x.bounds h.1).2.2.2.1.mpr a,j h.2 b]; rfl

theorem sharp_back {t : Presentation} (h : t.valid) (u : sharp t) :
    t.score.curvature = 48*t.score.level ∧ 24*t.score.cost = 5*t.score.curvature := by
  induction t with
  | empty => decide
  | single v =>
    obtain ⟨a,b⟩ := pin_back h.1 u.1
    have := u.2
    simp only [Presentation.score]; omega
  | split _ _ => exact False.elim u
  | sum x y i j =>
    obtain ⟨a,b⟩ := i h.1 u.1
    obtain ⟨c,d⟩ := j h.2 u.2
    simp only [Presentation.score,Score.add]; omega
end Connector

namespace Raw
open Laurent Moves

/-- Starting with a pair of finite input words and their normalized
polynomial in t. No caps, reducedness, plan, score or index supplied. -/
theorem main {x y : Expr} {v : Poly} {w : Int} (r : Represents x y w v)
    (u : V.UnitVal (value v)) (ρ : Marks) (s t : V) :
    ∃ b, ∃ p : Picture b, Trace ρ x y p ∧ b.score.curvature = curvature v ∧
      LMO.connected b = (b.score.level:Rat) ∧ 0 ≤ b.score.level ∧
      48*b.score.level ≤ curvature v ∧ curvature v ≤ 288*b.score.level ∧
      (b.score.level = 0 ↔ Circle x y) ∧ (b.score.level = 1 ↔ first b) ∧
      (curvature v = 48*b.score.level ↔ sharp b) ∧
      (24*b.score.cost = 5*curvature v ↔ sharp b) ∧
      (¬ Circle x y → 48 ≤ curvature v) ∧
      ∃ c, p.Words s t c ∧ 0 ≤ c ∧ c ≤ b.score.cost ∧ 2*c ≤ 63*b.score.level ∧
        24*c ≤ 5*curvature v ∧ (24*c = 5*curvature v → sharp b) ∧
        ∃ d, (Stability.reduce p).Words s t d ∧ 0 ≤ d ∧
          4*d ≤ 5*(curvature v - 48*b.score.level) ∧ 4*d ≤ 5*curvature v - 24*c := by
  obtain ⟨b,p,h,e⟩ := assemble x y ρ (r.det u)
  have f := Rat.intCast_inj.mp (e.trans r.invariants.2)
  obtain ⟨g,c,k,l⟩ := p.draw s t
  obtain ⟨⟨a,i,j⟩,m,n,z,_,E,F⟩ := paper _ g
  obtain ⟨d,w',D,G⟩ := Stability.deficits s t p c l
  have zero : b.score.level = 0 ↔ Circle x y := by
    refine ⟨fun q => from_trace h (z.mp q),fun q => ?_⟩
    have t := ((exact_result _ _).2.1.mp q).2
    have := Rat.intCast_inj.mp (e.trans (t.trans (show (0:Rat) = ((0:Int):Rat) by decide +kernel)))
    omega
  refine ⟨b,p,h,f,LMO.connected_eq g.valid,a,by omega,by omega,zero,first_iff g.valid,
    ⟨fun q => E (by omega),fun q => by have := (sharp_back g.valid q).1; omega⟩,
    ⟨fun q => F (by omega),fun q => by have := (sharp_back g.valid q).2; omega⟩,
    ?_,c,k,(Catalogue.size k).pos,l,by omega,by omega,fun q => F (by omega),
    d,w',(Catalogue.size w').pos,by omega,by omega⟩
  exact fun q => by have : b.score.level ≠ 0 := fun v => q (zero.mp v); omega

end Raw
end Jones.Arborescent
