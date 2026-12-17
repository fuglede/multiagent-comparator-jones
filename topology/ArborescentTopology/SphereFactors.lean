import ArborescentTopology.RejoinBalls

/-!
# Sphere sums of trefoil surgeries and their intrinsic multiplicity
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Three Periods Holonomy Direct

variable {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℤ}

/-- A decomposition of a closed three-manifold along spheres, with a ball
restoring each side. The initial spaces are specified up to homeomorphism.
The cutting spheres and all the gluing maps are independent of any knot. -/
inductive SphereFactors : (W : Type) → [TopologicalSpace W] → ℤ → Prop
  | empty {W : Type} [TopologicalSpace W] (e : W ≃ₜ RoundThree) : SphereFactors W 0
  | single {W : Type} [TopologicalSpace W] (e : W ≃ₜ trefoilSurgery.Space) : SphereFactors W 1
  | pair {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
      {m n : ℤ} (c : ClosedThree W) (h : SphereSum W X Y)
      (l : SphereFactors X m) (r : SphereFactors Y n) : SphereFactors W (m+n)

theorem surgery_manifold : ClosedThree trefoilSurgery.Space := by
  obtain ⟨e⟩ := surgery_cover
  have t : ClosedThree (tripleCover false).Space :=
    (bordered _).manifold (bordered _)
  exact t.move e

theorem SphereFactors.manifold (h : SphereFactors W n) : ClosedThree W := by
  cases h with
  | empty e => exact round_manifold.move e.symm
  | single e => exact surgery_manifold.move e.symm
  | pair c _ _ _ => exact c

theorem SphereSum.product (h : SphereSum W X Y)
    (a : ClosedThree W) (b : ClosedThree X) (c : ClosedThree Y) (x : X) (y : Y) (w : W) :
    Nonempty (FreeJoin (FundamentalGroup X x) (FundamentalGroup Y y) (FundamentalGroup W w)) := by
  have := a.separated
  have := b.separated
  have := c.separated
  have := a.paths
  have := b.paths
  have := c.paths
  exact h.group a.extension b.extension c.extension x y w

theorem SphereFactors.group (h : SphereFactors W n) (x : W) :
    FiveProduct (FundamentalGroup W x) n := by
  induction h with
  | empty e =>
    have := simple_of_round ⟨e⟩
    exact .empty inferInstance
  | single e =>
    have v := surgery_manifold.move e.symm
    have := v.compact
    have := v.separated
    exact .single (surgery_group e x).1.some
  | pair c h l r a b =>
    obtain ⟨y⟩ := l.manifold.paths.nonempty
    obtain ⟨z⟩ := r.manifold.paths.nonempty
    obtain ⟨j⟩ := h.product c l.manifold r.manifold y z x
    exact .join j (a y) (b z)

theorem SphereFactors.unique (a : SphereFactors W m) (b : SphereFactors W n) : m = n := by
  obtain ⟨x⟩ := a.manifold.paths.nonempty
  exact (a.group x).unique (b.group x)

theorem SphereFactors.invariant (a : SphereFactors W m) (b : SphereFactors X n)
    (w : W) (x : X) (e : FundamentalGroup W w ≃* FundamentalGroup X x) : m = n :=
  (a.group w).unique (.iso e (b.group x))

end Jones.Arborescent.Pillow.Geometry.Graph
