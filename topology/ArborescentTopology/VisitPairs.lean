import ArborescentTopology.Visit

/-!
# Two closed families of pairs over every branch value
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}
    {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E} {A B : Set W}

namespace Layer

variable {L : Layer K} {C : L.Caps}

variable {R : Roof L r p} {T : Travel L r} (D : Propagation R T)

variable [CompactSpace W] [T2Space W] (h : BranchMap r τ K) (c : IsCoveringMap p)

include h in
theorem Roof.visit_side (R : Roof L r p) (T : Travel L r) (y : K) (i : Bool) :
    ∃ z : R.Visit T, hit z = y ∧ side z = i := by
  obtain ⟨t,x,e⟩ := L.covers _ y.prop
  obtain ⟨u,v,b⟩ := T.onto h (R.over i x)
  subst x
  exact ⟨⟨(t,⟨(i,u),b.symm⟩),show L.run (t,u.val.1) ∈ K from e.symm ▸ y.prop⟩,Subtype.ext e,rfl⟩

omit [CompactSpace W] [T2Space W] in
theorem Roof.visit_mid (R : Roof L r p) (T : Travel L r) {y : K} {t : I} (u : L.Mid r)
    (e : L.run (t,u.val.1) = y.val) : ∃ z : R.Visit T, hit z = y ∧ mid z = u := by
  obtain ⟨i,b⟩ := R.both _ _ (T.over 0 u)
  exact ⟨⟨(t,⟨(i,u),b⟩),show L.run (t,u.val.1) ∈ K from e.symm ▸ y.prop⟩,Subtype.ext e,rfl⟩

include h c in
theorem Propagation.both {y : K} (l : y ∈ _root_.closure D.good) :
    ∃ z w : R.Visit T, hit z = y ∧ hit w = y ∧ side z = false ∧ side w = true ∧
      D.value z = D.value w := by
  let A := {z : R.Visit T × R.Visit T | side z.1 = false ∧ side z.2 = true}
  have o : IsClosed A :=
    (isClosed_eq continuous_fst.subtype_val.snd.subtype_val.fst continuous_const).inter
      (isClosed_eq continuous_snd.subtype_val.snd.subtype_val.fst continuous_const)
  have f (x) : ∃ z ∈ A, hit z.1 = x ∧ hit z.2 = x := by
    obtain ⟨u,b,i⟩ := R.visit_side h T x false
    obtain ⟨v,d,j⟩ := R.visit_side h T x true
    exact ⟨(u,v),⟨i,j⟩,b,d⟩
  obtain ⟨z,⟨i,j⟩,b,d,w⟩ := (D.open_pairs h c).2 A o f y l
  exact ⟨_,_,b,d,i,j,w⟩

include h c in
theorem Propagation.opposite {y : K} (l : y ∈ _root_.closure D.good) :
    ∃ z w : R.Visit T, hit z = y ∧ hit w = y ∧ mid z = L.partner h (mid w) ∧
      D.value z = D.value w := by
  let A := {z : R.Visit T × R.Visit T | mid z.1 = L.partner h (mid z.2)}
  have o : IsClosed A := isClosed_eq continuous_fst.subtype_val.snd.subtype_val.snd
    ((L.partner_cont h).comp continuous_snd.subtype_val.snd.subtype_val.snd)
  have f (x) : ∃ z ∈ A, hit z.1 = x ∧ hit z.2 = x := by
    obtain ⟨t,p,e⟩ := L.covers _ x.prop
    obtain ⟨w,g⟩ := h.quotient.surjective (L.run (half,p))
    let u : L.Mid r := ⟨(p,w),g⟩
    obtain ⟨a,b,i⟩ := R.visit_mid T (t := t) (y := x) (L.partner h u) e
    obtain ⟨z,d,j⟩ := R.visit_mid T (t := t) (y := x) u e
    exact ⟨(a,z),i.trans (congrArg (L.partner h) j.symm),b,d⟩
  obtain ⟨z,i,b,d,w⟩ := (D.open_pairs h c).2 A o f y l
  exact ⟨_,_,b,d,i,w⟩

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
