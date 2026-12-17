import ArborescentTopology.SeamLog

/-!
# An embedded planar lift of the whole seam intersection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph Periods Branched Holonomy

attribute [local instance] Branched.two_pos

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {b : Boundary → W} {L : Set W}

theorem Side.extension (d : Side b L) (a : IsEmbedding b) (p : LocalExtension W) :
    LocalExtension L := by
  let R := (L \ Set.range b)ᶜ
  have t : Set.range b ⊆ R := fun _ h q => q.2 h
  have h : Joint (rimOf d.inside) (rimOf t) Subtype.val Subtype.val := by
    refine ⟨IsEmbedding.subtypeVal,IsEmbedding.subtypeVal,?_⟩
    intro x y
    constructor
    · intro e
      have l : y.val ∈ Set.range b := by
        by_contra v
        exact y.prop ⟨e ▸ x.prop,v⟩
      obtain ⟨z,u⟩ := l
      exact ⟨z,Subtype.ext (e.trans u.symm),Subtype.ext u.symm⟩
    rintro ⟨z,rfl,rfl⟩
    rfl
  have s : Spans (Subtype.val : L → W) (Subtype.val : R → W) := by
    intro x
    by_cases v : x ∈ L
    · exact .inl ⟨⟨x,v⟩,rfl⟩
    exact .inr ⟨⟨x,fun h => v h.1⟩,rfl⟩
  have := isCompact_iff_compactSpace.mp d.closed.isCompact
  have : CompactSpace R := isCompact_iff_compactSpace.mp d.internal.isClosed_compl.isCompact
  exact h.cut_extension s (IsEmbedding.subtypeVal.of_comp_iff.mp a) p Comparison.boundary_extension

/-- A compact lift need not be connected. The quotient map is injective on the
entire lift, even if the original torus meets the sphere in a wild set. -/
def Planar (K : Set Torus) :=
  ∃ D : Set Plane, IsCompact D ∧ Set.InjOn wrap D ∧ wrap '' D = K

theorem Side.planar [PathConnectedSpace W] (d : Side b L) (a : IsEmbedding b)
    (p : LocalExtension W) [SimplyConnectedSpace L] (i : C(Torus,W)) (v : Injects i.continuous) :
    Planar (i ⁻¹' L) := by
  let K := i ⁻¹' L
  let f : C(K,Torus) := ⟨Subtype.val,continuous_subtype_val⟩
  let g : C(K,L) := ⟨fun z => ⟨i z.val,z.prop⟩,(i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have := isCompact_iff_compactSpace.mp d.closed.isCompact
  have := (d.extension a p).local_paths
  obtain ⟨s⟩ := p.small_loops
  obtain ⟨l,c,t⟩ := torus_lift s i v (⟨Subtype.val,continuous_subtype_val⟩ : C(L,W))
    f g (fun _ => rfl)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (d.closed.preimage i.continuous).isCompact
  refine ⟨Set.range l,isCompact_range c,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    rw [t,t] at h
    exact congrArg l (Subtype.ext h)
  rw [← Set.range_comp,show wrap ∘ l = Subtype.val from funext t,Subtype.range_coe]

end Jones.Arborescent.Pillow.Geometry.Brown
