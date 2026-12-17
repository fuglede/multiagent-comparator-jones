import ArborescentTopology.TraceIndex

/-!
# Decomposing the group of an actual standard cover along the trace of any reduction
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

theorem placed_presentation (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) : Nonempty (Diagram.Presentation K) := by
  obtain ⟨P,_⟩ := draw_presentation a b
  exact ⟨P.left,P.right,m.trans P.realizes⟩

theorem single_group (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) (d : BranchMap r τ K) (j : Standard τ)
    (w : W) (u : components s = 1) :
    ∃ (n : Nontrivial (FundamentalGroup W w)) (h : FixesFactor (FundamentalGroup W w)),
      ∀ i, Realized ((Family.single n h).part i).carrier s := by
  obtain ⟨P⟩ := placed_presentation a b m
  have := cover_paths P d j
  have k : Nontrivial (FundamentalGroup W w) := by
    refine not_subsingleton_iff_nontrivial.mp fun v => ?_
    have f : HasSimpleCover K :=
      ⟨W,_,inferInstance,inferInstance,_,_,d,j,simple_at v⟩
    have := components_zero.mpr (simple_trace t a b f m)
    omega
  have h := (component_test t a b m d j).resolve_right (fun g => by have := g.1;omega)
  exact ⟨k,h.2 w,fun _ => ⟨W,_,inferInstance,inferInstance,K,r,τ,w,ρ,p,x,y,A,B,
    d,j,a,b,m,t,⟨MulEquiv.refl _⟩⟩⟩

theorem trace_groups (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) (d : BranchMap r τ K) (j : Standard τ)
    (w : W) : ComponentGroups (FundamentalGroup W w) s := by
  induction t generalizing A B K W with
  | root e _ ih =>
    obtain ⟨D,E,i,k,u⟩ := root_motion e a b
    exact ih i k (m.trans (u.transport Three.round)) d j w
  | wind l v f _ ih =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,u⟩ := wind_motion x y z l v f
    exact ih g y (m.trans ((k.trans u).transport Three.round)) d j w
  | split u v _ _ ih jh =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    rw [vertical_leaf z u v] at k
    have H := m.trans (k.transport Three.round)
    obtain ⟨P⟩ := placed_presentation a b m
    obtain ⟨L,_⟩ := draw_presentation x infinity
    obtain ⟨R,_⟩ := draw_presentation y infinity
    obtain ⟨_,_,_,f,_,i⟩ := standard_cover L
    obtain ⟨_,_,_,g,_,o⟩ := standard_cover R
    obtain ⟨p⟩ := (cover_local L).2.2.nonempty
    obtain ⟨q⟩ := (cover_local R).2.2.nonempty
    obtain ⟨J⟩ := product_of_cut (placed_collared x) (placed_collared y) H d j
      (Graph.cover_extension_of_presentation P d j) f i g o p q w
    exact (ih x infinity (Screen.ambient_refl _) f i p).join
      (jh y infinity (Screen.ambient_refl _) g o q) J
  | base h t u =>
    have := Graph.simple_of_round (Comparison.sphere_of_unknot d j
      (m.trans (circle_sound (Moves.two h t u) _ _ a b)))
    exact ⟨Family.empty inferInstance,fun i => Empty.elim i⟩
  | @triple _ _ _ _ v f l n o i u k e g h =>
    obtain ⟨p,q,t⟩ := single_group (Trace.triple (ρ := ρ) (f := f) (a := l) (b := n) (c := o)
      i u k e g h) a b m d j w rfl
    exact ⟨Family.single p q,t⟩
  | @edge ρ _ _ _ _ _ _ _ _ _ _ e l n o i =>
    obtain ⟨p,q,t⟩ := single_group (Trace.edge (ρ := ρ) (e := e) l n o i) a b m d j w rfl
    exact ⟨Family.single p q,t⟩

end Jones.Arborescent.Pillow.Geometry.Direct
