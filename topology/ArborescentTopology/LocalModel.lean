import ArborescentTopology.GeometricSplice
import ArborescentTopology.ChartImports

/-!
# Transporting local Euclidean charts through embedded neighborhoods
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A chart at a point, expressed using Mathlib's open partial homeomorphisms. -/
def Around (Y : Type) [TopologicalSpace Y] (x : X) :=
  ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source

abbrev Euclidean (x : X) := Around Space x

theorem charted (p : ∀ x : X, Euclidean x) : Nonempty (ChartedSpace Space X) :=
  ⟨⟨Set.univ,fun x => (p x).choose,fun x => (p x).choose_spec,fun _ => trivial⟩⟩

theorem local_chart {f : X → Y} (h : IsEmbedding f) (x : X)
    (t : Set.range f ∈ 𝓝 (f x)) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ e x = f x := by
  let U := f ⁻¹' interior (Set.range f)
  have a : x ∈ U := mem_interior_iff_mem_nhds.mpr t
  have : Nonempty U := ⟨⟨x,a⟩⟩
  let j := (Subtype.val : U → X)
  have p : IsOpenEmbedding j := (isOpen_interior.preimage h.continuous).isOpenEmbedding_subtypeVal
  have b : Set.range (f ∘ j) = interior (Set.range f) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.prop
    intro w
    obtain ⟨z,rfl⟩ := interior_subset w
    exact ⟨⟨z,w⟩,rfl⟩
  have q : IsOpenEmbedding (f ∘ j) := ⟨h.comp p.isEmbedding,by rw [b];exact isOpen_interior⟩
  let u := p.toOpenPartialHomeomorph j
  let v := q.toOpenPartialHomeomorph (f ∘ j)
  have z : u.symm x = ⟨x,a⟩ := u.left_inv (show (⟨x,a⟩ : U) ∈ u.source from trivial)
  refine ⟨u.symm.trans v,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨u.map_source (show (⟨x,a⟩ : U) ∈ u.source from trivial),trivial⟩
  rw [OpenPartialHomeomorph.trans_apply,z]
  rfl

theorem Around.pull {f : X → Y} (h : IsEmbedding f) {x : X}
    (t : Set.range f ∈ 𝓝 (f x)) (a : Around Z (f x)) : Around Z x := by
  obtain ⟨u,s,b⟩ := local_chart h x t
  obtain ⟨v,r⟩ := a
  exact ⟨u.trans v,s,show u x ∈ v.source by rwa [b]⟩

theorem Around.push {f : X → Y} (h : IsEmbedding f) {x : X}
    (t : Set.range f ∈ 𝓝 (f x)) (a : Around Z x) : Around Z (f x) := by
  obtain ⟨u,s,b⟩ := local_chart h x t
  obtain ⟨v,r⟩ := a
  rw [← b]
  exact ⟨u.symm.trans v,u.map_source s,show u.symm (u x) ∈ v.source by rwa [u.left_inv s]⟩

theorem Around.prod {W : Type} [TopologicalSpace W] {x : X} {y : Y}
    (a : Around Z x) (b : Around W y) : Around (Z × W) (x,y) := by
  obtain ⟨u,s⟩ := a
  obtain ⟨v,t⟩ := b
  exact ⟨u.prod v,s,t⟩

theorem angle_chart (a : Angle) : Around ℝ a := by
  obtain ⟨t,rfl⟩ := phase_quotient.surjective a
  exact ⟨circle_cover.isLocalHomeomorph.localInverseAt t,
    circle_cover.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩

theorem torus_chart (z : Torus) : Around Plane z :=
  (angle_chart z.1).prod (angle_chart z.2)

end Jones.Arborescent.Pillow.Geometry.Charts
