import ArborescentTopology.Permute

/-!
# Realization of the sharp forest as a sum of signed pretzels
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Extremal

open Ball SumBall Screen Three
open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree

open Redraw

variable {x y z : Expr} {A B C : Set Ball} {v : Vertex} {f : Frame v}

theorem rational (a : Placed join x A) (u : x.box) {d : V} (e : d = Raw.orient x.vec) :
    A = slope d := by rw [e,slope_sign (Raw.signed _),a.rational_eq u]

theorem signed_triple (a : Placed join x A) (b : Placed join y B) (c : Placed join z C)
    (u : x.box) (w : y.box) (r : z.box)
    (e : f.a.x = Raw.orient z.vec) (g : f.b.x = Raw.orient x.vec) (h : f.c.x = Raw.orient y.vec)
    (t : Connector.Poincare v) :
    ∃ i, V.UnitVal i ∧ Ambient (numerator (join A B) C) (Signed i) := by
  have l := placed_collared a
  have m := placed_collared b
  have n := placed_collared c
  rw [rational a u g] at l ⊢
  rw [rational b w h] at m ⊢
  rw [rational c r e] at n ⊢
  have d : Boxes f.a.x f.b.x f.c.x := ⟨n,l,m,by rw [← f.wa];exact f.a.unit⟩
  rw [Connector.Poincare,f.denoms.1,f.denoms.2.1,f.denoms.2.2] at t
  obtain ⟨i,k,q⟩ := d.normalize t.1 t.2.1 t.2.2
  exact ⟨i,k,(SumBall.cycle ..).symm.trans q⟩

def closeCap (A : Set Ball) := Three.round '' capClose A

def Factor (K : Set RoundThree) :=
  ∃ e, V.UnitVal e ∧ Ambient K (Three.round '' Signed e)

/-- Vertical cuts keep the actual two balls. The index counts the
nonempty factors, with both signs counted positively. -/
inductive Sum235 : Set RoundThree → ℤ → Prop
  | empty {K} (a : Unknotted K) : Sum235 K 0
  | single {K} (a : Factor K) : Sum235 K 1
  | cut {K A B i j} (a : Collared A) (b : Collared B)
      (h : Ambient K (closeCap (join A B))) (l : Sum235 (closeCap A) i)
      (r : Sum235 (closeCap B) j) : Sum235 K (i+j)

variable {K L : Set RoundThree} {i : ℤ}

theorem Factor.pre (h : Factor L) (a : Ambient K L) : Factor K := by
  obtain ⟨e,u,f⟩ := h
  exact ⟨e,u,a.trans f⟩

theorem Sum235.pre (h : Sum235 L i) (a : Ambient K L) : Sum235 K i := by
  cases h with
  | empty r => exact .empty (a.trans r)
  | single r => exact .single (r.pre a)
  | cut p q f l r => exact .cut p q (a.trans f) l r

theorem Sum235.index (h : Sum235 K i) :
    0 ≤ i ∧ (i = 0 → Unknotted K) ∧ (i = 1 → Factor K) := by
  induction h with
  | empty a => exact ⟨le_rfl,fun _ => a,by omega⟩
  | single a => exact ⟨by decide,by omega,fun _ => a⟩
  | @cut K A B i j a b f _ _ l r =>
    refine ⟨by omega,fun z => ?_,fun z => ?_⟩
    · exact (f.trans ((erase_left B a (l.2.1 (by omega))).transport Three.round)).trans
        (r.2.1 (by omega))
    · by_cases d : i = 0
      · exact (r.2.2 (by omega)).pre
          (f.trans ((erase_left B a (l.2.1 d)).transport Three.round))
      · exact (l.2.2 (by omega)).pre
          (f.trans ((erase_right A b (r.2.1 (by omega))).transport Three.round))

variable {ρ : Marks} {d : Presentation} {p : Picture d}

theorem sharp_trace (h : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (s : Connector.sharp d) :
    Sum235 (Three.round '' numerator A B) d.score.level := by
  induction h generalizing A B with
  | root r _ ih =>
    obtain ⟨D,E,u,v,m⟩ := root_motion r a b
    exact (ih u v s).pre (m.transport Three.round)
  | wind u v f _ ih =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,m⟩ := wind_motion x y z u v f
    exact (ih g y s).pre ((k.trans m).transport Three.round)
  | split u v _ _ ih jh =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    rw [vertical_leaf z u v] at k
    exact .cut (placed_collared x) (placed_collared y) (k.transport Three.round)
      (ih x infinity s.1) (jh y infinity s.2)
  | base u v r => exact .empty (all_rational _ u v r _ _ a b)
  | @triple _ _ _ _ v f _ _ _ u w r e g j =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨i,t,l⟩ := signed_triple x y z u w r e g j s.1
    change Sum235 _ v.l
    rw [(Connector.pin_back f.witness.valid s.1).1]
    exact .single ⟨i,t,(k.trans l).transport Three.round⟩
  | edge => exact False.elim s

theorem sharp_diagram (P : Diagram.Presentation K)
    (h : Trace ρ P.left.raw P.right.raw p) (t : Connector.sharp d) :
    Sum235 K d.score.level := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  exact (sharp_trace h a b t).pre
    (P.realizes.trans ((numerator_relative l r).symm.transport Three.round))

open Raw.Laurent

theorem equality (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    ∃ z, ∃ p : Picture z, Trace (fun _ => ⟨0,0⟩) P.left.raw P.right.raw p ∧
      LMO.connected z = (z.score.level:Rat) ∧
      48*z.score.level ≤ curvature P.coefficients ∧
      (24*(crossings K:ℤ) = 5*curvature P.coefficients ∨
        curvature P.coefficients = 48*z.score.level →
        Sum235 K z.score.level ∧ curvature P.coefficients = 48*z.score.level ∧
        (crossings K:ℤ) ≤ 10*z.score.level) := by
  obtain ⟨z,p,v,_,e,g,_,r,_,_,_,b,_,j,t,_⟩ :=
    reduction_bound P h u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  refine ⟨z,p,v,e,g,fun a => ?_⟩
  have s := a.elim t r.mp
  exact ⟨sharp_diagram P v s,r.mpr s,by have := r.mpr s; omega⟩

theorem first_gap (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (a : curvature P.coefficients = 48) :
    Factor K := by
  obtain ⟨z,p,t,_,_,g,i,e,_⟩ :=
    reduction_bound P h u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  exact (sharp_diagram P t (e.mp (by omega))).index.2.2 (by omega)

end Jones.Arborescent.Pillow.Geometry.Extremal
