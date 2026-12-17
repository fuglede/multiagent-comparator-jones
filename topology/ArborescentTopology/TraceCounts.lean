import ArborescentTopology.TraceFactors

/-!
# Intrinsic component counts and spherical triple counts from the cover group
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

variable {G H : Type} [Group G] [Group H] {s' : Forest}

theorem Realized.restricted (a : Realized G s) : Restrictions G ↔ Parts235 s := by
  obtain ⟨W,_,_,_,K,r,τ,w,ρ,p,x,y,A,B,d,j,f,g,m,t,⟨e⟩⟩ := a
  obtain ⟨P⟩ := placed_presentation f g m
  have := cover_paths P d j
  rw [← (recognize_trace t f g m d j).1]
  exact ⟨fun h => restricted_point (h.sub e.symm.toMonoidHom e.symm.injective),
    fun h => (h w).sub e.toMonoidHom e.injective⟩

abbrev Spherical (s : Forest) := {i : Component s // Parts235 (atComponent s i)}

def sphericalCount (s : Forest) := Nat.card (Spherical s)

theorem ComponentGroups.invariant (a : ComponentGroups G s) (b : ComponentGroups H s')
    (e : G ≃* H) : components s = components s' ∧ sphericalCount s = sphericalCount s' := by
  obtain ⟨f,h⟩ := a.matching b e
  have k (i) : Parts235 (atComponent s i) ↔ Parts235 (atComponent s' (f i)) := by
    obtain ⟨T,_,x,y⟩ := h i
    exact x.restricted.symm.trans y.restricted
  exact ⟨by rw [← card_components,← card_components,Nat.card_congr f],
    Nat.card_congr (Equiv.subtypeEquiv f k)⟩

theorem spherical_sum (s t : Forest) :
    sphericalCount (.sum s t) = sphericalCount s + sphericalCount t := by
  have := finite_components s
  have := finite_components t
  let f : Spherical (.sum s t) ≃ Spherical s ⊕ Spherical t := {
    toFun := by
      rintro ⟨(i|j),h⟩
      · exact .inl ⟨i,h⟩
      exact .inr ⟨j,h⟩
    invFun := Sum.elim (fun i => ⟨.inl i.val,i.prop⟩) (fun j => ⟨.inr j.val,j.prop⟩)
    left_inv := by rintro ⟨(i|j),h⟩ <;> rfl
    right_inv := by rintro (⟨i,h⟩|⟨j,h⟩) <;> rfl }
  exact (Nat.card_congr f).trans Nat.card_sum

theorem spherical_pos : 0 < sphericalCount s ↔ Nonempty (Spherical s) := by
  have := finite_components s
  exact Nat.card_pos_iff.trans ⟨And.left,fun n => ⟨n,inferInstance⟩⟩

theorem presented_groups (P : Diagram.Presentation K) (d : BranchMap r τ K)
    (j : Standard τ) (w : W) (t : Trace ρ P.left.raw P.right.raw p) :
    ComponentGroups (FundamentalGroup W w) s := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  exact trace_groups t a b (P.realizes.trans ((numerator_relative l r).symm.transport Three.round))
    d j w

theorem counts_invariant {L : Set RoundThree} {marking : Marks} {q : Picture s'}
    (P : Diagram.Presentation K) (Q : Diagram.Presentation L) (m : Ambient K L)
    (u : Trace ρ P.left.raw P.right.raw p) (v : Trace marking Q.left.raw Q.right.raw q) :
    components s = components s' ∧ sphericalCount s = sphericalCount s' := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨w⟩ := (cover_local P).2.2.nonempty
  obtain ⟨H,_,e⟩ := m
  have h := d.transport (H.atTime 1)
  rw [e] at h
  exact (presented_groups P d j w u).invariant (presented_groups Q h j w v) (MulEquiv.refl _)

end Jones.Arborescent.Pillow.Geometry.Direct
