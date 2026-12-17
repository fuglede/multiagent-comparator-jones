import ArborescentTopology.KnotCounts

/-!
# Additivity under cuts and the exact effect of replacing signed summands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly
open Trimming (Trim Cut)

variable {K L M J : Set RoundThree} {i j m n m' n' : ℤ}
    {ρ : Marks} {s : Forest} {p : Picture s}

theorem cut_presentations (h : Cut K L M) :
    Nonempty (Presentation K) ∧ Nonempty (Presentation L) ∧ Nonempty (Presentation M) := by
  obtain ⟨A,B,_,_,_,_,p,q,e,rfl,rfl⟩ := h
  obtain ⟨P,_⟩ := (Trimming.capped (p.sum q)).presentation e
  obtain ⟨Q,_⟩ := (Trimming.capped p).presentation (Screen.ambient_refl _)
  obtain ⟨R,_⟩ := (Trimming.capped q).presentation (Screen.ambient_refl _)
  exact ⟨⟨P⟩,⟨Q⟩,⟨R⟩⟩

theorem cut_join (h : Cut K L M) (P : Presentation K) (Q : Presentation L) (R : Presentation M) :
    ∃ (x : (Branched.closure Q).Space) (y : (Branched.closure R).Space)
      (w : (Branched.closure P).Space),
      Nonempty (FreeJoin (FundamentalGroup _ x) (FundamentalGroup _ y) (FundamentalGroup _ w)) := by
  obtain ⟨A,B,_,_,a,b,_,_,m,rfl,rfl⟩ := h
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨_,_,_,f,_,k⟩ := standard_cover Q
  obtain ⟨_,_,_,g,_,l⟩ := standard_cover R
  obtain ⟨x⟩ := (cover_local Q).2.2.nonempty
  obtain ⟨y⟩ := (cover_local R).2.2.nonempty
  obtain ⟨w⟩ := (cover_local P).2.2.nonempty
  exact ⟨x,y,w,product_of_cut a b m d j (closure_extension P) f k g l x y w⟩

theorem KnotCounts.add (h : Cut K L M) (a : KnotCounts L n m) (b : KnotCounts M n' m') :
    KnotCounts K (n+n') (m+m') := by
  obtain ⟨⟨P⟩,_⟩ := cut_presentations h
  obtain ⟨Q,_,_,_,i,u,s,rfl,rfl⟩ := a
  obtain ⟨R,_,_,_,o,v,t,rfl,rfl⟩ := b
  obtain ⟨x,y,w,⟨J⟩⟩ := cut_join h P Q R
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨_,_,_,f,_,k⟩ := standard_cover Q
  obtain ⟨_,_,_,g,_,l⟩ := standard_cover R
  obtain ⟨c,r⟩ := (knot_iff P d j w).mp (J.perfect.mpr
    ⟨(knot_iff Q f k x).mpr ⟨Q.isKnot i,u⟩,(knot_iff R g l y).mpr ⟨R.isKnot o,v⟩⟩)
  obtain ⟨z,p,e,_⟩ := Screen.reduction_bound P c.connected r (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  have H := (presented_groups Q f k x s).join (presented_groups R g l y t) J
  obtain ⟨l,r'⟩ := H.invariant (presented_groups P d j w e) (MulEquiv.refl _)
  rw [components] at l
  rw [spherical_sum] at r'
  exact ⟨P,_,z,p,c.connected,r,e,by omega,by omega⟩

theorem KnotCounts.split (h : Cut K L M) (a : KnotCounts K n m) :
    ∃ i j k l, KnotCounts L i j ∧ KnotCounts M k l ∧ n = i+k ∧ m = j+l := by
  obtain ⟨_,⟨Q⟩,⟨R⟩⟩ := cut_presentations h
  obtain ⟨P,_,_,_,i,u,_⟩ := id a
  obtain ⟨x,y,w,⟨J⟩⟩ := cut_join h P Q R
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨_,_,_,f,_,k⟩ := standard_cover Q
  obtain ⟨_,_,_,g,_,l⟩ := standard_cover R
  obtain ⟨b,c⟩ := J.perfect.mp ((knot_iff P d j w).mpr ⟨P.isKnot i,u⟩)
  obtain ⟨o,v⟩ := (knot_iff Q f k x).mp b
  obtain ⟨p,t⟩ := (knot_iff R g l y).mp c
  obtain ⟨_,_,s⟩ := knot_counts Q o.connected v
  obtain ⟨_,_,e⟩ := knot_counts R p.connected t
  exact ⟨_,_,_,_,s,e,a.unique (KnotCounts.add h s e)⟩

theorem trim_counts (t : Trim K J i) (h : KnotCounts K n m) :
    KnotCounts J (n-i) (m-i) := by
  induction t generalizing n m with
  | keep a => simpa using h.move a
  | discard a b =>
    obtain ⟨rfl,rfl⟩ := h.unique (KnotCounts.single a)
    simpa using KnotCounts.empty b
  | pair a b _ _ l r =>
    obtain ⟨j,k,p,q,u,v,e,f⟩ := h.split a
    convert KnotCounts.add b (l u) (r v) using 1 <;> omega

end Jones.Arborescent.Pillow.Geometry.Direct
