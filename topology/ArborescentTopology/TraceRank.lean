import ArborescentTopology.FiveRank

/-!
# A rank lower bound for all nonempty components of a unit reduction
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

def ComponentBound (G : Type) [Group G] (n : ℕ) :=
  ∀ t : Group.FG G, Subsingleton (Group.Abelianization G) → 2*n ≤ @Group.rank G _ t

theorem single_bound (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) (d : BranchMap r τ K) (j : Standard τ)
    (w : W) (u : components s = 1) : ComponentBound (FundamentalGroup W w) (components s) := by
  obtain ⟨_,_,_⟩ := single_group t a b m d j w u
  intro g e
  rw [u,mul_one]
  exact perfect_rank e

theorem ComponentBound.join {G H L : Type} [Group G] [Group H] [Group L] {m n : ℕ}
    (a : ComponentBound G m) (b : ComponentBound H n) (J : FreeJoin G H L) :
    ComponentBound L (m+n) := by
  intro g k
  obtain ⟨_,_⟩ := J.fg_parts
  obtain ⟨l,r⟩ := J.perfect.mp k
  rw [J.rank,mul_add]
  exact Nat.add_le_add (a inferInstance l) (b inferInstance r)

theorem trace_bound (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) (d : BranchMap r τ K) (j : Standard τ)
    (w : W) : ComponentBound (FundamentalGroup W w) (components s) := by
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
    exact ComponentBound.join (ih x infinity (Screen.ambient_refl _) f i p)
      (jh y infinity (Screen.ambient_refl _) g o q) J
  | base => exact fun _ _ => Nat.zero_le _
  | @triple _ _ _ _ v f l n o i u k e g h =>
    exact single_bound (Trace.triple (ρ := ρ) (f := f) (a := l) (b := n) (c := o)
      i u k e g h) a b m d j w rfl
  | @edge ρ _ _ _ _ _ _ _ _ _ _ e l n o i =>
    exact single_bound (Trace.edge (ρ := ρ) (e := e) l n o i) a b m d j w rfl

theorem presented_rank (P : Diagram.Presentation K) (i : IsConnected K)
    (u : V.UnitVal (Raw.Laurent.value P.coefficients)) (d : BranchMap r τ K)
    (j : Standard τ) (w : W) [Group.FG (FundamentalGroup W w)]
    (t : Trace ρ P.left.raw P.right.raw p) :
    2 * components s ≤ Group.rank (FundamentalGroup W w) := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  exact trace_bound t a b (P.realizes.trans ((numerator_relative l r).symm.transport Three.round))
    d j w inferInstance ((standard_unit_iff P i d j w).mp u)

end Jones.Arborescent.Pillow.Geometry.Direct
