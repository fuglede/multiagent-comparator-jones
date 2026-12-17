import ArborescentTopology.FrameGroups

/-!
# Detecting a nontrivial vertical decomposition from any reduction
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Reduced Redraw Assembly Jones.Arborescent.Tree

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {A B : Set Ball}
    {x y z : Expr} {C : Set Ball}
    {ρ : Marks} {s : Jones.Arborescent.Tree.Presentation} {p : Picture s}

def PresentedComposite (K : Set RoundThree) :=
  ∃ A B, Collared A ∧ Collared B ∧ Ambient K (closeCap (join A B)) ∧
    Nonempty (Diagram.Presentation (closeCap A)) ∧ Nonempty (Diagram.Presentation (closeCap B)) ∧
    ¬ Unknotted (closeCap A) ∧ ¬ Unknotted (closeCap B)

theorem composite_iff (k : ¬ Unknotted K) : PresentedComposite K ↔ ¬ PresentedPrime K := by
  constructor
  · rintro ⟨A,B,a,b,m,⟨P⟩,⟨Q⟩,l,r⟩ h
    exact (h.2 a b m P Q).elim l r
  intro t
  by_contra v
  apply t
  refine ⟨k,?_⟩
  intro A B a b m P Q
  by_contra w
  exact v ⟨A,B,a,b,m,⟨P⟩,⟨Q⟩,not_or.mp w⟩

theorem not_fixed (d : BranchMap r τ K) (j : Standard τ) (u : PresentedComposite K) :
    ¬ FixedLoops W := by
  intro h
  obtain ⟨A,B,a,b,m,⟨P⟩,⟨Q⟩,v,w⟩ := u
  obtain ⟨U,p,s⟩ := uncap_presented a P
  obtain ⟨V,q,t⟩ := uncap_presented b Q
  exact (fixed_cut (U := U) (V := V) p q s t d j h m).elim
    (fun z => v ((simple_iff P).mp z)) (fun z => w ((simple_iff Q).mp z))

theorem component_test (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) (d : BranchMap r τ K) (j : Standard τ) :
    (components s ≤ 1 ∧ FixedLoops W) ∨ (1 < components s ∧ PresentedComposite K) := by
  induction t generalizing A B with
  | root r _ ih =>
    obtain ⟨D,E,i,k,u⟩ := root_motion r a b
    exact ih i k (m.trans (u.transport Three.round))
  | wind l v f _ ih =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,u⟩ := wind_motion x y z l v f
    exact ih g y (m.trans ((k.trans u).transport Three.round))
  | @split _ _ _ _ s t p q u v l r ih jh =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    rw [vertical_leaf z u v] at k
    have H := m.trans (k.transport Three.round)
    have L := placed_collared x
    have R := placed_collared y
    have i : components s = 0 ↔ Unknotted (closeCap D) := no_components l x infinity
    have g : components t = 0 ↔ Unknotted (closeCap E) := no_components r y infinity
    rw [components]
    by_cases w : components s = 0
    · rw [w,zero_add]
      exact jh y infinity (H.trans ((Screen.erase_left E L (i.mp w)).transport Three.round))
    by_cases f : components t = 0
    · rw [f,add_zero]
      exact ih x infinity (H.trans ((Screen.erase_right D R (g.mp f)).transport Three.round))
    obtain ⟨P,_⟩ := draw_presentation x infinity
    obtain ⟨Q,_⟩ := draw_presentation y infinity
    exact .inr ⟨by omega,D,E,L,R,H,⟨P⟩,⟨Q⟩,mt i.mpr w,mt g.mpr f⟩
  | base h t u =>
    exact .inl ⟨Nat.zero_le _,fixed_unknot d j (m.trans (circle_sound (Moves.two h t u) _ _ a b))⟩
  | @triple _ _ _ _ v f l n o i u w e g h =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    exact .inl ⟨le_rfl,fixed_frame d j x y z i u w e g h l n o (m.trans (k.transport Three.round))⟩
  | edge i l _ _ =>
    exact .inl ⟨le_rfl,fixed_edge i l a b m d j⟩

end Jones.Arborescent.Pillow.Geometry.Direct
