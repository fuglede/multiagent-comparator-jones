import ArborescentTopology.FiniteLevels

/-!
# Classifying the finite perfect fundamental groups of spaces with a cut system
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Three Holonomy Direct

variable {W : Type} [TopologicalSpace W]

theorem CutSystem.finite_iff (d : CutSystem W) (m : ClosedThree W) (x : W) :
    Finite (FundamentalGroup W x) ∧ Subsingleton (Group.Abelianization (FundamentalGroup W x)) ↔
    Nonempty (W ≃ₜ RoundThree) ∨ Nonempty (W ≃ₜ trefoilSurgery.Space) := by
  have := m.compact
  have := m.separated
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨K,P,_,_,r,j⟩ := realize (d.reduce m x a)
    exact (finite_perfect P r j x h a).imp (cover_sphere_iff P r j).mpr (factor_surgery r j)
  rintro (s|u)
  · have := simple_of_round s
    exact ⟨inferInstance,(Group.Abelianization.surjective_of _).subsingleton⟩
  obtain ⟨e⟩ := u
  obtain ⟨g⟩ := (surgery_group e x).1
  exact ⟨Finite.of_injective _ g.injective,five_perfect g⟩

theorem CutSystem.surgery_iff (d : CutSystem W) (m : ClosedThree W) (x : W) :
    Nonempty (W ≃ₜ trefoilSurgery.Space) ↔ Nonempty (FundamentalGroup W x ≃* Five.Group5) := by
  have := m.compact
  have := m.separated
  constructor
  · rintro ⟨e⟩
    exact (surgery_group e x).1
  rintro ⟨g⟩
  obtain ⟨K,P,_,_,r,j⟩ := realize (d.reduce m x (five_perfect g))
  exact factor_surgery r j ((factor_group_iff P r j x).mpr ⟨g⟩)

theorem CutSystem.finite_tensor_iff (d : CutSystem W) (m : ClosedThree W) (x : W)
    (h : Finite (FundamentalGroup W x)) (ρ : Raw.Marks) (n : ℚ) :
    HasTensorLevel W ρ n ↔ Subsingleton (Group.Abelianization (FundamentalGroup W x)) ∧
      (Nat.card (FundamentalGroup W x) : ℚ) = 1 + 119 * n := by
  have := m.compact
  have := m.separated
  constructor
  · intro l
    exact ⟨((d.finite_iff m x).mpr ((finite_level l x h).imp And.right And.right)).2,
      finite_formula l x h⟩
  rintro ⟨a,e⟩
  obtain ⟨K,P,_,_,r,j⟩ := realize (d.reduce m x a)
  obtain ⟨i,u⟩ := (Periods.knot_iff P r j x).mp a
  obtain ⟨z,p,t,_⟩ := Screen.reduction_bound P i.connected u ρ ⟨0,0⟩ ⟨0,0⟩
  have k := presented_level P r j t
  have b := finite_formula k x h
  rw [show n = LMO.connected z by linarith]
  exact k

theorem ClosedTree.finite_iff [T2Space W] (d : ClosedTree W) (x : W) :
    Finite (FundamentalGroup W x) ∧ Subsingleton (Group.Abelianization (FundamentalGroup W x)) ↔
    Nonempty (W ≃ₜ RoundThree) ∨ Nonempty (W ≃ₜ trefoilSurgery.Space) :=
  d.system.finite_iff d.manifold x

end Jones.Arborescent.Pillow.Geometry.Graph
