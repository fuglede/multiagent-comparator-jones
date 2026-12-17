import ArborescentTopology.PantsUnion
import ArborescentTopology.BranchBound

/-!
# Transporting a standard double cover and its boundary coordinates
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {p : X → Z} {τ : X → X} {K : Set Z} (e : X ≃ₜ Y)

def conjugate (e : X ≃ₜ Y) (τ : X → X) := e ∘ τ ∘ e.symm

theorem conjugate_apply (x : X) : conjugate e τ (e x) = e (τ x) := by
  simp [conjugate]

theorem transfer (h : BranchMap p τ K) : BranchMap (p ∘ e.symm) (conjugate e τ) K := by
  refine ⟨h.quotient.comp e.symm.isQuotientMap,e.continuous.comp
    (h.continuous.comp e.symm.continuous),?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [conjugate_apply,conjugate_apply,h.invol _]
  · intro v w
    obtain ⟨x,rfl⟩ := e.surjective v
    obtain ⟨y,rfl⟩ := e.surjective w
    simp only [Function.comp_apply,e.symm_apply_apply,h.orbit,conjugate_apply,e.injective.eq_iff]
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Function.comp_apply,e.symm_apply_apply,h.fixed,conjugate_apply,e.injective.eq_iff]

theorem axis (x : X) (h : Axis τ x) : Axis (conjugate e τ) (e x) :=
  h.push e.isEmbedding (by rw [Set.range_eq_univ.mpr e.surjective];exact univ_mem)
    (fun z => (conjugate_apply e z).symm)

theorem standard_move (a : Standard τ) : Standard (conjugate e τ) := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [conjugate_apply,e.injective.eq_iff]
  exact fun h => axis e _ (a _ h)

variable {A : Set Ball} (C : TangleCover X A)

def move : TangleCover Y A where
  map := C.map ∘ e.symm
  deck := conjugate e C.deck
  port := e ∘ C.port
  branch := transfer e C.branch
  embedding := e.isEmbedding.comp C.embedding
  over t := by simp [C.over]
  equivariant t := by simp [conjugate,C.equivariant]
  boundary y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [Function.comp_apply,e.symm_apply_apply,C.boundary,Set.mem_range,e.injective.eq_iff]

theorem axial (a : Axial C) : Axial (move e C) := by
  obtain ⟨F,u⟩ := a.collar
  let G : Charts.Collar (move e C).port :=
    ⟨e ∘ F.put,e.isEmbedding.comp F.embed,fun t => congrArg e (F.wall t),
     fun t => near_comp e.isEmbedding
       (by rw [Set.range_eq_univ.mpr e.surjective];exact univ_mem) (F.near t)⟩
  refine ⟨⟨G,fun z => ?_⟩,?_⟩
  · exact (congrArg e (u z)).trans (conjugate_apply e _).symm
  intro y h b
  obtain ⟨x,rfl⟩ := e.surjective y
  have n : x ∉ Set.range C.port := by
    rintro ⟨t,rfl⟩
    exact h ⟨t,rfl⟩
  exact axis e x (a.inside _ n (e.injective ((conjugate_apply e _).symm.trans b)))

end Jones.Arborescent.Pillow.Geometry.Graph
