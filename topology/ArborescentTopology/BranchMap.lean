import ArborescentTopology.CoverImports
import ArborescentTopology.Stability

/-!
# Two-sheeted quotient maps and the covering off the fixed locus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A quotient by a continuous involution with prescribed branch values. -/
structure BranchMap (p : X → Y) (τ : X → X) (B : Set Y) : Prop where
  quotient : IsQuotientMap p
  continuous : Continuous τ
  invol : Function.Involutive τ
  orbit : ∀ x y, p x = p y ↔ x = y ∨ x = τ y
  fixed : ∀ x, p x ∈ B ↔ τ x = x

namespace BranchMap

variable {p : X → Y} {τ : X → X} {B : Set Y} (h : BranchMap p τ B)

include h

theorem over (x : X) : p (τ x) = p x := (h.orbit _ _).mpr (.inr rfl)

theorem openMap : IsOpenMap p := by
  intro U a
  apply h.quotient.isOpen_preimage.mp
  rw [show p ⁻¹' (p '' U) = U ∪ τ ⁻¹' U by
    ext x
    constructor
    · rintro ⟨y,c,e⟩
      rcases (h.orbit y x).mp e with rfl | rfl
      · exact .inl c
      · exact .inr c
    · rintro (c|c)
      · exact ⟨_,c,rfl⟩
      · exact ⟨τ x,c,h.over x⟩]
  exact a.union (a.preimage h.continuous)

theorem fiber (x : X) : p ⁻¹' {p x} = {x,τ x} := by
  ext y
  exact h.orbit y x

theorem one {y} (a : y ∈ B) : (p ⁻¹' {y}).ncard = 1 := by
  obtain ⟨x,rfl⟩ := h.quotient.surjective y
  rw [h.fiber,(h.fixed x).mp a,Set.insert_eq_of_mem (Set.mem_singleton x),Set.ncard_singleton]

theorem two {y} (a : y ∉ B) : (p ⁻¹' {y}).ncard = 2 := by
  obtain ⟨x,rfl⟩ := h.quotient.surjective y
  rw [h.fiber]
  exact Set.ncard_pair (fun e => a ((h.fixed x).mpr e.symm))

theorem local_chart [T2Space X] : IsLocalHomeomorphOn p (p ⁻¹' Bᶜ) := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  have t : x ≠ τ x := fun e => hx ((h.fixed x).mpr e.symm)
  obtain ⟨U,V,a,b,c,d,e⟩ := t2_separation t
  have o := a.inter (b.preimage h.continuous)
  refine ⟨U ∩ τ ⁻¹' V,o.mem_nhds ⟨c,d⟩,
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨h.quotient.continuous.comp continuous_subtype_val,Set.injOn_iff_injective.mp ?_,
      h.openMap.comp o.isOpenMap_subtype_val⟩⟩
  intro i hi j hj f
  rcases (h.orbit _ _).mp f with g|rfl
  · exact g
  · exact (Set.disjoint_left.mp e hi.1 hj.2).elim

theorem covering [T2Space X] [T2Space Y] [CompactSpace X] : IsCoveringMapOn p Bᶜ :=
  .of_isLocalHomeomorphOn h.quotient.continuous h.local_chart

theorem complement [T2Space X] [T2Space Y] [CompactSpace X] :
    IsCoveringMap (Bᶜ.restrictPreimage p) := h.covering.isCoveringMap_restrictPreimage _

theorem transport (f : Y ≃ₜ Z) : BranchMap (f ∘ p) τ (f '' B) := by
  refine ⟨f.isQuotientMap.comp h.quotient,h.continuous,h.invol,?_,?_⟩
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,f.injective.eq_iff,h.orbit]
  intro x
  rw [Function.comp_apply,← h.fixed]
  exact ⟨fun ⟨z,a,e⟩ => f.injective e ▸ a,fun a => ⟨_,a,rfl⟩⟩

end BranchMap

end Jones.Arborescent.Pillow.Geometry.Branched
