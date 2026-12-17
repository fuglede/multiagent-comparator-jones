import ArborescentTopology.SphereCriterionSum

/-!
# Detection and tensor level of sphere sums from a cut system
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Three Periods Holonomy Direct

variable {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℤ}

theorem SphereFactors.tensor (a : SphereFactors W n) {ρ : Raw.Marks} {v : ℚ}
    (h : HasTensorLevel W ρ v) : v = n := by
  have := a.manifold.compact
  have := a.manifold.separated
  obtain ⟨x⟩ := a.manifold.paths.nonempty
  exact product_level x (a.group x) h

theorem CutSystem.sphere_factors_iff (d : CutSystem W) (c : ClosedThree W) (w : W) :
    SphereFactors W n ↔ FiveProduct (FundamentalGroup W w) n := by
  refine ⟨fun h => h.group w,?_⟩
  intro h
  have := c.compact
  have := c.separated
  obtain ⟨_,P,_,_,r,j⟩ := realize (d.reduce c w h.perfect)
  exact (sphere_group_iff P r j w).mpr h

theorem CutSystem.restricted_iff (d : CutSystem W) (c : ClosedThree W) (w : W) :
    Reduced.Restrictions (FundamentalGroup W w) ∧
      Subsingleton (Group.Abelianization (FundamentalGroup W w)) ↔ ∃ n, SphereFactors W n := by
  have := c.compact
  have := c.separated
  have := c.paths
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨_,P,_,_,p,j⟩ := realize (d.reduce c w h)
    obtain ⟨i,u⟩ := (Periods.knot_iff P p j w).mp h
    obtain ⟨_,_,t,_,_,b,_⟩ := sphere_comparison P p j i.connected u (fun _ => ⟨0,0⟩)
    exact b.mp (restricted_curvature P p j i.connected u (restricted_point r) t)
  rintro ⟨_,a⟩
  exact ⟨(a.group w).restrictions,(a.group w).perfect⟩

theorem CutSystem.sphere_level (d : CutSystem W) (a : SphereFactors W n)
    (ρ : Raw.Marks) (v : ℚ) : HasTensorLevel W ρ v ↔ v = n := by
  refine ⟨a.tensor,?_⟩
  rintro rfl
  have c := a.manifold
  have := c.compact
  have := c.separated
  obtain ⟨w⟩ := c.paths.nonempty
  obtain ⟨_,P,_,_,r,j⟩ := realize (d.reduce c w (a.group w).perfect)
  obtain ⟨i,u,_⟩ := sphere_diagram P r j a
  obtain ⟨_,_,t,_⟩ := Screen.reduction_bound P i.connected u ρ ⟨0,0⟩ ⟨0,0⟩
  have g := presented_level P r j t
  rwa [a.tensor g] at g

theorem ClosedTree.sphere_factors_iff [T2Space W] (d : ClosedTree W) (w : W) :
    SphereFactors W n ↔ FiveProduct (FundamentalGroup W w) n :=
  d.system.sphere_factors_iff d.manifold w

theorem CutSystem.isomorphic {v : X} {w : W} (a : CutSystem W) (b : CutSystem X)
    (c : ClosedThree W) (d : ClosedThree X) (e : FundamentalGroup W w ≃* FundamentalGroup X v) :
    SphereFactors W n ↔ SphereFactors X n :=
  ⟨fun s => (b.sphere_factors_iff d v).mpr (.iso e.symm (s.group w)),
    fun s => (a.sphere_factors_iff c w).mpr (.iso e (s.group v))⟩

end Jones.Arborescent.Pillow.Geometry.Graph
