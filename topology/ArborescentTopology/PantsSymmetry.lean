import ArborescentTopology.PantsPorts
import ArborescentTopology.DeckBands

/-!
# The product involution and the branch set of the three-port piece
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

def reflection (v : Product) := product (Interface.mirror annular_paired (product.symm v))

theorem reflection_eq (v) : includeBase (reflection v) = swap (includeBase v) := by
  obtain ⟨z,rfl⟩ := product.surjective v
  rw [reflection,product.symm_apply_apply,product_eq,pattern_mirror,product_eq]

theorem reflection_inlet (i : Bool) (t : Torus) :
    reflection (inlet i t) = inlet i (-t) := by
  unfold reflection inlet
  rw [product.symm_apply_apply]
  cases i <;> rfl

theorem reflection_outlet (t : Torus) : reflection (outlet t) = outlet (-t) := by
  apply include_embedding.injective
  rw [reflection_eq,outlet_eq,outlet_eq]
  exact swap_wall t

def region := Set.range (solidMap ∘ includeBase)

def down (u : Product) : region := ⟨solidMap (includeBase u),u,rfl⟩

theorem connector : BranchMap down reflection (Subtype.val ⁻¹' Ball.flat) := by
  refine ⟨IsQuotientMap.of_surjective_continuous ?_ ?_,?_,?_,?_,?_⟩
  · rintro ⟨_,u,rfl⟩
    exact ⟨u,rfl⟩
  · exact (Branched.horizontal.quotient.continuous.comp include_embedding.continuous).subtype_mk _
  · apply include_embedding.continuous_iff.mpr
    rw [show includeBase ∘ reflection = swap ∘ includeBase from funext reflection_eq]
    exact Branched.horizontal.continuous.comp include_embedding.continuous
  · intro x
    apply include_embedding.injective
    rw [reflection_eq,reflection_eq,Branched.horizontal.invol _]
  · intro x y
    rw [Subtype.ext_iff]
    change solidMap (includeBase x) = solidMap (includeBase y) ↔ _
    rw [Branched.horizontal.orbit,← reflection_eq,include_embedding.injective.eq_iff,
      include_embedding.injective.eq_iff]
  intro x
  change solidMap (includeBase x) ∈ Ball.flat ↔ _
  rw [Branched.horizontal.fixed,← reflection_eq,include_embedding.injective.eq_iff]

end Jones.Arborescent.Pillow.Geometry.Graph
