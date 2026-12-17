import ArborescentTopology.SimpleClassification
import ArborescentTopology.CutRealization

/-!
# The sphere criterion for presented covers, product trees and cut systems
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Three Direct

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}

theorem simple_of_round (a : Nonempty (W ≃ₜ RoundThree)) : SimplyConnectedSpace W := by
  obtain ⟨e⟩ := a
  have := Holonomy.round_simply_connected
  exact e.toHomotopyEquiv.simplyConnectedSpace

section Presented

variable [CompactSpace W] [T2Space W] (P : Diagram.Presentation K)
    (h : BranchMap r τ K) (a : Standard τ)

include P h a in
theorem cover_simple_iff : SimplyConnectedSpace W ↔ Unknotted K := by
  constructor
  · intro j
    exact (simple_iff P).mp ⟨W,_,inferInstance,inferInstance,_,_,h,a,j⟩
  exact fun u => simple_of_round (Comparison.sphere_of_unknot h a u)

include P h a in
theorem cover_sphere_iff : Nonempty (W ≃ₜ RoundThree) ↔ Unknotted K :=
  ⟨fun e => (cover_simple_iff P h a).mp (simple_of_round e),Comparison.sphere_of_unknot h a⟩

include h a in
theorem tensor_sphere_iff {ρ : Raw.Marks} {z : Jones.Arborescent.Tree.Presentation}
    {p : Assembly.Picture z} (t : Raw.Trace ρ P.left.raw P.right.raw p) :
    LMO.connected z = 0 ↔ Nonempty (W ≃ₜ RoundThree) :=
  (tensor_zero_iff P t).trans (cover_sphere_iff P h a).symm

end Presented

/-- This conclusion uses only the manifold structure and the specified
decomposition. There is no branch presentation among the hypotheses. -/
theorem CutSystem.sphere_iff (d : CutSystem W) (m : ClosedThree W) :
    Nonempty (W ≃ₜ RoundThree) ↔ SimplyConnectedSpace W := by
  refine ⟨simple_of_round,?_⟩
  intro t
  have := m.compact
  have := m.separated
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  have f : Subsingleton (Group.Abelianization (FundamentalGroup W w)) :=
    (Group.Abelianization.surjective_of _).subsingleton
  obtain ⟨K,P,_,_,h,a⟩ := realize (d.reduce m w f)
  exact (cover_sphere_iff P h a).mpr ((cover_simple_iff P h a).mp t)

theorem ClosedTree.sphere_iff [T2Space W] (d : ClosedTree W) :
    Nonempty (W ≃ₜ RoundThree) ↔ SimplyConnectedSpace W :=
  d.system.sphere_iff d.manifold

end Jones.Arborescent.Pillow.Geometry.Graph
