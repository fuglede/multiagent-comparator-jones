import ArborescentTopology.CapRim

/-!
# Any reduction on the punctured boundary extends across the capping ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]

open Comparison
open Direct (halves polarBlock polar_axis polar_skin)
attribute [local instance] radius_connected
attribute [local irreducible] Ball.pt hem polarBlock


variable {a : Cochain Ball G} {F : Lift → G} {g : G}

variable {D : Type} [Group D] {φ : G →* D} {H : Subgroup D} {f : Ball → D}

open scoped Classical

theorem Wound.extend (w : Wound a F g) (b : Reduce poles (pull a (pt 1)) φ H (f ∘ pt 1)) :
    ∃ k : Ball → D, Reduce rays a φ H k ∧ ∀ z, k (pt 1 z) = f (pt 1 z) := by
  let o := Comparison.start
  let z₀ := f (wind o)
  let L (z) := φ (F z * (F o)⁻¹) * z₀
  let k := fun x => if x ∈ Ball.edge then f x else L (Function.invFun wind x)
  have t (z : Lift) : (k (wind z))⁻¹ * L z ∈ H := by
    by_cases v : wind z ∈ Ball.edge
    · simp only [k,ite_eq_left v]
      exact w.rim b fringe_start v
    obtain ⟨i,u⟩ := wind_eq.mp (Function.invFun_eq (f := wind) ⟨z,rfl⟩)
    have h : step o i ∈ fringe := by
      change wind (step o i) ∈ Ball.edge
      rw [wind_step]
      exact fringe_start
    have d := H.inv_mem (w.rim b fringe_start h)
    rw [wind_step] at d
    simp only [k,ite_eq_right v,u,L]
    simpa only [o,z₀,w.period,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,
      inv_mul_cancel_left] using d
  refine ⟨k,?_,fun p => ite_eq_left ((mem_edge _).mpr ⟨_,rfl⟩)⟩
  intro x h
  obtain ⟨z,rfl⟩ := wind_range.mpr h
  rw [← wind_nhds,eventually_map]
  filter_upwards [w.read z] with y m
  have v := H.mul_mem (t y) (H.inv_mem (t z))
  change a (wind z) (wind y) * F z = F y at m
  simpa only [L,← m,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,
    mul_inv_cancel_left,inv_mul_cancel_left] using v

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
