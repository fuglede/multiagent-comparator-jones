import ArborescentTopology.LiftedCollar

/-!
# A branched cover with round total space and its description by two balls
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Branched Comparison Ball Direct Graph

def HasRoundCover (K : Set RoundThree) :=
  ∃ r τ : RoundThree → RoundThree, BranchMap r τ K ∧ Charts.Standard τ

variable {W X : Type} [TopologicalSpace W] [TopologicalSpace X] {K : Set RoundThree}
  {d : I} {r : W → RoundThree} {τ : W → W}

theorem round_cover (k : BranchMap r τ K) (j : Charts.Standard τ) (e : W ≃ₜ RoundThree) :
    HasRoundCover K := by
  let f := e ∘ τ ∘ e.symm
  have v (x) : e.symm (f x) = τ (e.symm x) := e.symm_apply_apply _
  refine ⟨r ∘ e.symm,f,⟨k.quotient.comp e.symm.isQuotientMap,
    e.continuous.comp (k.continuous.comp e.symm.continuous),?_,?_,?_⟩,?_⟩
  · intro x
    apply e.symm.injective
    rw [v,v,k.invol (e.symm x)]
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,k.orbit,e.symm.injective.eq_iff,← v,
      e.symm.injective.eq_iff]
  · intro x
    rw [Function.comp_apply,k.fixed,← v,e.symm.injective.eq_iff]
  intro x h
  exact Charts.Axis.pull e.symm.isEmbedding (by rw [e.symm.range_coe];exact univ_mem) v
    (j _ ((v x).symm.trans (congrArg e.symm h)))

theorem HasRoundCover.move (h : HasRoundCover K) (e : RoundThree ≃ₜ RoundThree) :
    HasRoundCover (e '' K) := by
  obtain ⟨_,_,a,b⟩ := h
  exact ⟨_,_,a.transport e,b⟩

theorem HasRoundCover.simple (h : HasRoundCover K) : HasSimpleCover K := by
  obtain ⟨_,_,a,b⟩ := h
  exact ⟨_,_,Charts.round_manifold.compact,inferInstance,_,_,a,b,Holonomy.round_simply_connected⟩

theorem round_iff (P : Diagram.Presentation K) : HasRoundCover K ↔ Unknotted K := by
  refine ⟨fun h => (simple_iff P).mp h.simple,fun u => ?_⟩
  obtain ⟨c,_,_,d,_,j⟩ := Charts.standard_cover P
  have := c.separated
  have := c.compact
  obtain ⟨e⟩ := sphere_of_unknot d j u
  exact round_cover d j e

theorem restored_round [T2Space X] {i : Boundary → W} (s : Restored i X)
    (e : W ≃ₜ Ball) (u : ∀ p, e (i p) = pt 1 p) : Nonempty (X ≃ₜ RoundThree) := by
  obtain ⟨f,g,a,b⟩ := s
  have v : Joint (pt 1) (pt 1) (f ∘ e.symm) g := by
    refine ⟨a.left.comp e.symm.isEmbedding,a.right,?_⟩
    intro x y
    rw [Function.comp_apply,a.meet]
    exact exists_congr fun p => and_congr_left' (by rw [e.symm_apply_eq,u])
  have t : Spans (f ∘ e.symm) g := by
    intro x
    rcases b x with ⟨y,rfl⟩|m
    · exact .inl ⟨e y,congrArg f (e.symm_apply_apply _)⟩
    exact .inr m
  obtain ⟨h,_⟩ := v.equivalence seam_standard.1 t seam_standard.2
  exact ⟨h.trans round⟩

end Jones.Arborescent.Pillow.Geometry.Brown
