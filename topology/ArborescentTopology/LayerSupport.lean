import ArborescentTopology.LayerFibres

/-!
# Connectedness of the middle sheets over the projected knot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}

namespace Layer

variable (L : Layer K) (h : BranchMap r τ K)

/-- Pull the middle double back to the knot, keeping the two preimages of
a crossing distinct. -/
def above (r : W → RoundThree) := {z : K × L.Mid r |
  z.1.val = L.run (0,z.2.val.1) ∨ z.1.val = L.run (1,z.2.val.1)}

theorem above_closed (r : W → RoundThree) : IsClosed (L.above r) := by
  have c (t : I) := isClosed_eq (f := fun z : K × L.Mid r => z.1.val)
    continuous_fst.subtype_val
    (L.cont.comp ((continuous_const (y := t)).prodMk continuous_snd.subtype_val.fst))
  exact (c 0).union (c 1)

theorem covers_ends (y : K) :
    ∃ x, y.val = L.run (0,x) ∨ y.val = L.run (1,x) := by
  obtain ⟨t,x,e⟩ := L.covers _ y.prop
  have k : L.run (t,x) ∈ K := e ▸ y.prop
  rcases L.clear k with rfl|rfl|b
  · exact ⟨x,Or.inl e.symm⟩
  · exact ⟨x,Or.inr e.symm⟩
  exact ⟨x,Or.inl (e.symm.trans (b _ 0))⟩

theorem ends_same {y : RoundThree} {p q : Boundary}
    (a : y = L.run (0,p) ∨ y = L.run (1,p)) (b : y = L.run (0,q) ∨ y = L.run (1,q)) :
    p = q := by
  rcases a with a|a <;> rcases b with b|b <;> exact (L.same (a.symm.trans b)).1

variable [CompactSpace W] [T2Space W]

include h in
theorem above_connected : ConnectedSpace (L.above r) := by
  have := L.mid_compact h
  have := round_manifold.compact
  have := isCompact_iff_compactSpace.mp (isOpen_compl_iff.mp (complement_open h)).isCompact
  have := isCompact_iff_compactSpace.mp (L.above_closed r).isCompact
  have := isConnected_iff_connectedSpace.mp L.connected
  let f (z : L.above r) : K := z.val.1
  let d (z : L.above r) : L.above r := ⟨(z.val.1,L.partner h z.val.2),z.prop⟩
  let S := {y : K | ∃ q, (y.val = L.run (0,q) ∨ y.val = L.run (1,q)) ∧ L.run (half,q) ∈ K}
  have c : Continuous f := continuous_subtype_val.fst
  have s : Function.Surjective f := by
    intro x
    obtain ⟨q,a⟩ := L.covers_ends x
    obtain ⟨y,e⟩ := h.quotient.surjective (L.run (half,q))
    exact ⟨⟨(x,⟨(q,y),e⟩),a⟩,rfl⟩
  have t : BranchMap f d S := by
    refine ⟨c.isClosedMap.isQuotientMap c s,
      (c.prodMk ((L.partner_cont h).comp continuous_subtype_val.snd)).subtype_mk _,
      fun x => Subtype.ext (Prod.ext rfl (L.partner_twice h x.val.2)),?_,?_⟩
    · intro x y
      constructor
      · intro w
        have u : x.val.2.val.1 = y.val.2.val.1 :=
          L.ends_same x.prop (by rw [show x.val.1 = y.val.1 from w];exact y.prop)
        exact (mid_pair h u).imp (fun v => Subtype.ext (Prod.ext w v))
          (fun v => Subtype.ext (Prod.ext w v))
      rintro (rfl|rfl) <;> rfl
    intro x
    have m : f x ∈ S ↔ L.run (half,x.val.2.val.1) ∈ K := by
      refine ⟨?_,fun e => ⟨_,x.prop,e⟩⟩
      rintro ⟨q,a,b⟩
      rwa [L.ends_same x.prop a]
    rw [m,← x.val.2.prop,h.fixed]
    exact ⟨fun e => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl e))),
      fun e => congrArg (fun z : L.above r => z.val.2.val.2) e⟩
  obtain ⟨x,e,k⟩ := L.meets
  have v := (L.same e).2.resolve_left zero_ne_one
  exact t.connected ⟨⟨_,k⟩,x,Or.inl rfl,by rwa [v _ 0]⟩

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
