import ArborescentTopology.ProjectionRank

/-!
# The open set of agreement of lifts above compact fibres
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

namespace Agreement

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T2Space Y] {q : X → Y} {a : X → E}

def good (q : X → Y) (a : X → E) := {y | ∀ u v, q u = y → q v = y → a u = a v}

/-- Equality is open on pairs in one fibre of a covering. Compactness
of the parameter space gives simultaneous agreement near each good point. -/
theorem neighborhood (c : IsCoveringMap p) (b : Continuous q) (e : Continuous a)
    (u : ∀ x y, q x = q y → p (a x) = p (a y)) :
    IsOpen (good q a) ∧ ∀ D : Set (X × X), IsClosed D →
      (∀ y, ∃ z ∈ D, q z.1 = y ∧ q z.2 = y) →
      ∀ y ∈ _root_.closure (good q a), ∃ z ∈ D, q z.1 = y ∧ q z.2 = y ∧ a z.1 = a z.2 := by
  let R := {z : X × X | q z.1 = q z.2}
  have : CompactSpace R := isCompact_iff_compactSpace.mp
    (isClosed_eq (b.comp continuous_fst) (b.comp continuous_snd)).isCompact
  let v (z : R) := q z.val.1
  let l (z : R) := a z.val.1
  let r (z : R) := a z.val.2
  have t : Continuous v := b.comp continuous_subtype_val.fst
  have h : Continuous l := e.comp continuous_subtype_val.fst
  have j : Continuous r := e.comp continuous_subtype_val.snd
  have m : p ∘ l = p ∘ r := funext fun z => u _ _ z.prop
  have i := c.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus h j m
  have k := c.isSeparatedMap.isClosed_eqLocus h j m
  constructor
  · have s : good q a = (v '' {z | l z = r z}ᶜ)ᶜ := by
      ext y
      constructor
      · rintro w ⟨z,g,rfl⟩
        exact g (w _ _ rfl (Eq.symm z.prop))
      intro w x z r s
      by_contra f
      exact w ⟨⟨(x,z),r.trans s.symm⟩,f,r⟩
    rw [s]
    exact (t.isClosedMap _ i.isClosed_compl).isOpen_compl
  intro D d w y cl
  have o := t.isClosedMap _ ((d.preimage (continuous_subtype_val (p := fun z => z ∈ R))).inter k)
  have f : good q a ⊆ v '' ((Subtype.val : R → X × X) ⁻¹' D ∩ {z | l z = r z}) := by
    refine fun z g => ?_
    obtain ⟨u,n,j,i⟩ := w z
    exact ⟨⟨u,j.trans i.symm⟩,⟨n,g _ _ j i⟩,j⟩
  obtain ⟨z,⟨h,j⟩,e⟩ := closure_minimal f o cl
  exact ⟨z.val,h,e,(Eq.symm z.prop).trans e,j⟩

end Agreement

end Jones.Arborescent.Pillow.Geometry.Comparison
