import ArborescentTopology.SingleFive

/-!
# Recognizing signed pretzel summands across arbitrary iterated collared cuts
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

/-- The cuts may have capped sides with no known diagram. -/
inductive Contains235 : Set RoundThree → Prop
  | here {K : Set RoundThree} (f : Extremal.Factor K) : Contains235 K
  | cut {K : Set RoundThree} {A B : Set Ball} (a : Collared A) (b : Collared B) (m : Ambient K (closeCap (join A B)))
      (i : Bool) (p : Contains235 (closeCap (if i then B else A))) : Contains235 K

theorem contains_of_occurs (h : Trimming.Occurs K) : Contains235 K := by
  induction h with
  | here f => exact .here f
  | left v _ ih =>
    obtain ⟨A,B,_,_,a,b,_,_,m,rfl,rfl⟩ := v
    exact .cut a b m false ih
  | right v _ ih =>
    obtain ⟨A,B,_,_,a,b,_,_,m,rfl,rfl⟩ := v
    exact .cut a b m true ih

theorem Contains235.group (h : Contains235 K) (d : BranchMap r τ K)
    (j : Standard τ) (l : LocalExtension W) (w : W) : HasFive (FundamentalGroup W w) := by
  induction h generalizing W with
  | here f =>
    obtain ⟨e⟩ := factor_surgery d j f
    exact HasFive.of_iso (surgery_group e w).1.some
  | cut a b m u' _ ih =>
    obtain ⟨⟨X,_,_,_,_,_,p,q,u,v⟩,⟨Y,_,_,_,_,_,g,k,i,t⟩⟩ := cut_covers a b m d j l
    obtain ⟨x⟩ := v.nonempty
    obtain ⟨y⟩ := t.nonempty
    obtain ⟨J⟩ := product_of_cut a b m d j l p q g k x y w
    cases u'
    · exact HasFive.adjoin J (.inl (ih p q u x))
    exact HasFive.adjoin J (.inr (ih g k i y))

theorem occurs_of_spherical (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) (h : 0 < sphericalCount s) :
    Trimming.Occurs K := by
  induction t generalizing A B K with
  | root r _ ih =>
    obtain ⟨D,E,v,k,w⟩ := root_motion r a b
    exact ih v k (m.trans (w.transport Three.round)) h
  | wind l v f _ ih =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,w⟩ := wind_motion x y z l v f
    exact ih g y (m.trans ((k.trans w).transport Three.round)) h
  | @split _ _ _ _ s t p q l v _ _ ih jh =>
    obtain ⟨D,E,F,x,y,z,w⟩ := expose_sum a b
    rw [vertical_leaf z l v] at w
    have H := m.trans (w.transport Three.round)
    have c : Trimming.Cut K (closeCap D) (closeCap E) :=
      ⟨D,E,_,_,placed_collared x,placed_collared y,⟨_,D,x,.refl _,rfl⟩,
        ⟨_,E,y,.refl _,rfl⟩,H,rfl,rfl⟩
    rw [spherical_sum] at h
    by_cases f : 0 < sphericalCount s
    · exact .left c (ih x infinity (Screen.ambient_refl _) f)
    exact .right c (jh y infinity (Screen.ambient_refl _) (by omega))
  | base =>
    obtain ⟨i,_⟩ := spherical_pos.mp h
    exact Empty.elim i
  | triple i j k e f g =>
    obtain ⟨_,r⟩ := spherical_pos.mp h
    obtain ⟨D,E,F,x,y,z,w⟩ := expose_sum a b
    obtain ⟨v,u,d⟩ := signed_triple x y z i j k e f g r
    exact .here ⟨v,u,m.trans ((w.trans d).transport Three.round)⟩
  | edge =>
    obtain ⟨_,r⟩ := spherical_pos.mp h
    exact False.elim r

theorem occurs_iff (P : Diagram.Presentation K) (t : Trace ρ P.left.raw P.right.raw p) :
    (Trimming.Occurs K ↔ Contains235 K) ∧ (Contains235 K ↔ 0 < sphericalCount s) := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨w⟩ := (cover_local P).2.2.nonempty
  have a : Contains235 K → 0 < sphericalCount s :=
    fun h => (presented_groups P d j w t).five_iff.mp (h.group d j (closure_extension P) w)
  have b : 0 < sphericalCount s → Trimming.Occurs K := by
    obtain ⟨A,i,l⟩ := P.left.placed
    obtain ⟨B,k,r⟩ := P.right.placed
    exact occurs_of_spherical t i k
      (P.realizes.trans ((numerator_relative l r).symm.transport Three.round))
  exact ⟨⟨contains_of_occurs,b ∘ a⟩,⟨a,contains_of_occurs ∘ b⟩⟩

end Jones.Arborescent.Pillow.Geometry.Direct
