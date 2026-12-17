import ArborescentTopology.MeshReading

/-!
# Small independent displacements preserve the cyclic order of finitely many visits
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

open CircuitOrder

def Room (m : α → Source) (r : ℝ) :=
  ∀ i j, 2*r < CircuitOrder.dist (m i).2 (m j).2

theorem room_exists [Finite α] (m : α → Source) :
    ∃ r : ℝ, 0 < r ∧ Room m r := by
  have t : ∀ᶠ r : ℝ in 𝓝[>] 0, Room m r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have g : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝 (2*0)) :=
        (continuous_const.mul continuous_id' : Continuous (fun r : ℝ => 2*r)).continuousWithinAt
      rwa [mul_zero] at h
    exact g.eventually (eventually_lt_nhds (CircuitOrder.positive _ _))
  exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and t).exists

theorem arc_shift_eq (z : Source) (u : a ∈ arc z r) (v : d ∈ arc z r) (p : a ≠ d) :
    CircuitOrder.dist a.2 d.2 ≤ 2*r ∨ CircuitOrder.dist d.2 a.2 ≤ 2*r := by
  obtain ⟨x,g,rfl⟩ := u
  obtain ⟨y,h,rfl⟩ := v
  have t : x ≠ y := fun e => p (by rw [e])
  rcases le_total 2 (2*r) with e|e
  · exact .inl ((CircuitOrder.bounded _ _).trans e)
  rcases t.lt_or_gt with l|l
  · have c : y-x ≤ 2*r := by linarith [g.1,h.2]
    exact .inl ((CircuitOrder.unique (sub_pos.mpr l) (c.trans e) (by
      change phase y - phase x = (z.2+phase y) - (z.2+phase x)
      abel)).trans_le c)
  have c : x-y ≤ 2*r := by linarith [g.2,h.1]
  exact .inr ((CircuitOrder.unique (sub_pos.mpr l) (c.trans e) (by
    change phase x - phase y = (z.2+phase x) - (z.2+phase y)
    abel)).trans_le c)

theorem Room.separate (t : Room m r) (p : Function.Injective m)
    {i j} (u : m i ∈ arc a r) (v : m j ∈ arc a r) : i = j := by
  by_contra e
  exact (arc_shift_eq _ u v (p.ne e)).elim (t i j).not_ge (t j i).not_ge

theorem Room.mono (t : Room m r) (e : s ≤ r) : Room m s :=
  fun i j => lt_of_le_of_lt (by linarith) (t i j)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
