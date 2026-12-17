import ArborescentTopology.FiniteReduction

/-!
# Classification at finite fundamental group without a level hypothesis
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Assembly Redraw

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}
    {x y : Expr} {A B : Set Ball} {ρ : Marks}
    {z : Jones.Arborescent.Tree.Presentation} {p : Picture z}

/-- Every surviving component is a rational triple of absolute
denominators 2, 3 and 5. This tests no curvature data. -/
def Parts235 : Jones.Arborescent.Tree.Presentation → Prop
  | .empty => True
  | .single v => Connector.Poincare v
  | .sum x y => Parts235 x ∧ Parts235 y
  | .split .. => False

theorem trivial_parts {v : Jones.Arborescent.Tree.Presentation} (t : v.trivial) : Parts235 v := by
  induction v with
  | empty => exact True.intro
  | single _ | split _ _ => exact False.elim t
  | sum _ _ l r => exact ⟨l t.1,r t.2⟩

theorem finite_parts (d : BranchMap r τ K) (j : Standard τ) (h : FiniteLoops W)
    (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) :
    Parts235 z ∧ (z.trivial ∨ Connector.first z ∧ Factor K) := by
  induction t generalizing A B with
  | root r _ ih =>
    obtain ⟨D,E,i,k,u⟩ := root_motion r a b
    exact ih i k (m.trans (u.transport Three.round))
  | wind l v f _ ih =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,u⟩ := wind_motion x y z l v f
    exact ih g y (m.trans ((k.trans u).transport Three.round))
  | split u v l r ih jh =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    rw [vertical_leaf z u v] at k
    rcases one_simple_side d j h x y (m.trans (k.transport Three.round)) with w|w
    · have p := simple_trace l x infinity w (Screen.ambient_refl _)
      have t := circle_sound (Moves.from_trace l p) D _ x infinity
      have c := Screen.erase_left E (placed_collared x) t
      obtain ⟨a,w⟩ := jh y infinity (m.trans ((k.trans c).transport Three.round))
      refine ⟨⟨trivial_parts p,a⟩,?_⟩
      rcases w with q|⟨q,f⟩
      · exact .inl ⟨p,q⟩
      exact .inr ⟨.inr ⟨p,q⟩,f⟩
    have q := simple_trace r y infinity w (Screen.ambient_refl _)
    have t := circle_sound (Moves.from_trace r q) E _ y infinity
    have c := Screen.erase_right D (placed_collared y) t
    obtain ⟨a,w⟩ := ih x infinity (m.trans ((k.trans c).transport Three.round))
    refine ⟨⟨a,trivial_parts q⟩,?_⟩
    rcases w with p|⟨p,f⟩
    · exact .inl ⟨p,q⟩
    exact .inr ⟨.inl ⟨p,q⟩,f⟩
  | base => exact ⟨True.intro,.inl True.intro⟩
  | @triple _ _ _ _ _ _ l n o i u w e f g =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    have v := m.trans (k.transport Three.round)
    have r := finite_frame d j h x y z i u w e f g l n o v
    obtain ⟨s,t,p⟩ := signed_triple x y z i u w e f g r
    exact ⟨r,.inr ⟨r,s,t,v.trans (p.transport Three.round)⟩⟩
  | edge i l _ _ =>
    obtain ⟨f,_,k⟩ := reduced_torus i l a b m d j
    have := h (f (wrap 0))
    obtain ⟨e⟩ := lattice 0
    exact (Infinite.not_finite (Finite.of_injective _ ((k (wrap 0)).comp e.symm.injective))).elim

theorem finite_trace (d : BranchMap r τ K) (j : Standard τ) (h : FiniteLoops W)
    (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) :
    z.trivial ∨ Connector.first z ∧ Factor K :=
  (finite_parts d j h t a b m).2

theorem finite_tensor (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (h : FiniteLoops W) (t : Trace ρ P.left.raw P.right.raw p) :
    (LMO.connected z = 0 ∧ Unknotted K) ∨ (LMO.connected z = 1 ∧ Factor K) := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  rcases finite_trace d j h t a b
    (P.realizes.trans ((numerator_relative l r).symm.transport Three.round)) with i|⟨i,f⟩
  · have u := (reduction_iff P t).mp i
    exact .inl ⟨(tensor_zero_iff P t).mpr u,u⟩
  have v := (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid
  exact .inr ⟨by rw [LMO.connected_eq v,(Connector.first_iff v).mpr i,Int.cast_one],f⟩

end Jones.Arborescent.Pillow.Geometry.Direct
