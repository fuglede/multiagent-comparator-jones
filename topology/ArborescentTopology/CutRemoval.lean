import ArborescentTopology.RemovalInterval

/-!
# Removal in a cut system is detected by the abstract fundamental group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Three Periods Holonomy Direct

variable {W X Y U V Z : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Z] {i j m n : ℤ}

open Reduced (GroupCounts HasFive)

theorem CutSystem.counts (d : CutSystem W) (c : ClosedThree W) (w : W)
    (u : Subsingleton (Group.Abelianization (FundamentalGroup W w))) :
    ∃ n m, GroupCounts (FundamentalGroup W w) n m := by
  have := c.compact
  have := c.separated
  obtain ⟨_,P,_,_,r,j⟩ := realize (d.reduce c w u)
  obtain ⟨a,b⟩ := (Periods.knot_iff P r j w).mp u
  obtain ⟨_,_,h⟩ := knot_counts P a.connected b
  exact ⟨_,_,(h.cover.group r j w).2⟩

theorem CutSystem.removals (d : CutSystem W) (c : ClosedThree W) (w : W)
    (u : Subsingleton (Group.Abelianization (FundamentalGroup W w)))
    (f : GroupCounts (FundamentalGroup W w) n m) :
    (Removes W i ↔ 0 ≤ i ∧ i ≤ m) ∧ (FiveSummand (FundamentalGroup W w) i ↔ 0 ≤ i ∧ i ≤ m) := by
  have := c.compact
  have := c.separated
  obtain ⟨_,P,_,_,r,j⟩ := realize (d.reduce c w u)
  obtain ⟨a,b⟩ := (Periods.knot_iff P r j w).mp u
  obtain ⟨_,_,h⟩ := knot_counts P a.connected b
  obtain ⟨rfl,rfl⟩ := f.unique (h.cover.group r j w).2
  exact (h.interval r j w).2

theorem CutSystem.removal_iff (d : CutSystem W) (c : ClosedThree W) (w : W)
    (u : Subsingleton (Group.Abelianization (FundamentalGroup W w))) :
    Removes W i ↔ FiveSummand (FundamentalGroup W w) i := by
  obtain ⟨_,_,h⟩ := d.counts c w u
  obtain ⟨l,r⟩ := d.removals (i := i) c w u h
  exact l.trans r.symm

theorem CutSystem.removal_one (d : CutSystem W) (c : ClosedThree W) (w : W)
    (u : Subsingleton (Group.Abelianization (FundamentalGroup W w))) :
    Removes W 1 ↔ HasFive (FundamentalGroup W w) := by
  obtain ⟨_,_,h⟩ := d.counts c w u
  rw [(d.removals c w u h).1,h.detect]
  omega

theorem CutSystem.residual (d : CutSystem W) (c : ClosedThree W) (w : W)
    (u : Subsingleton (Group.Abelianization (FundamentalGroup W w)))
    (f : GroupCounts (FundamentalGroup W w) n m) :
    ∃ (Z : Type) (_ : TopologicalSpace Z), SphereRemoval W Z m ∧ ClosedTree Z ∧
      ∀ z : Z, Subsingleton (Group.Abelianization (FundamentalGroup Z z)) ∧
        GroupCounts (FundamentalGroup Z z) (n-m) 0 ∧ ¬ HasFive (FundamentalGroup Z z) := by
  have := c.compact
  have := c.separated
  obtain ⟨_,P,_,_,r,j⟩ := realize (d.reduce c w u)
  obtain ⟨a,b⟩ := (Periods.knot_iff P r j w).mp u
  obtain ⟨_,_,h⟩ := knot_counts P a.connected b
  obtain ⟨rfl,rfl⟩ := f.unique (h.cover.group r j w).2
  obtain ⟨J,t,k⟩ := h.partial f.bounds.1 le_rfl
  rw [sub_self] at k
  obtain ⟨Q,_⟩ := id k
  obtain ⟨_,_,_,q,_,o⟩ := standard_cover Q
  refine ⟨_,_,t.lift a r j q o,tree_iff.mpr ⟨J,Q,_,_,q,o⟩,fun z => ?_⟩
  obtain ⟨s,v⟩ := k.cover.group q o z
  exact ⟨s,v,fun y => (lt_irrefl _) (v.detect.mp y)⟩

end Jones.Arborescent.Pillow.Geometry.Graph
