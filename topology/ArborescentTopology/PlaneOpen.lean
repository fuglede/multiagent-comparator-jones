import ArborescentTopology.PlaneEssential

/-!
# Invariance of domain in the plane from antipodal winding
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace Sense

variable {F : Plane → Plane} {x y : Plane} {r : ℝ} {S : Set Plane}

theorem interior_image (c : Continuous F) (e : InjOn F S) (p : S ∈ 𝓝 x) :
    F '' S ∈ 𝓝 (F x) := by
  obtain ⟨r,h,q⟩ := small_circle p
  filter_upwards [clear_center c e h q] with y k
  by_contra v
  let f (z : I × Angle) := F (around x r z.2) - (F x + (1-z.1.val) • (y-F x))
  have t : Continuous f := by unfold f around;have := vector_cont;fun_prop
  have w (i z) : f (i,z) ≠ 0 := sub_ne_zero.mpr (k (σ i,z))
  have a : Log (fun z => arg (f (0,z))) := by simpa [f,LiftsAt] using missing c q v
  apply essential c e h q
  simpa [f,LiftsAt] using shift_arg t w a

theorem plane_open_at (c : Continuous F) (e : InjOn F S) (p : S ∈ 𝓝 x) :
    𝓝 (F x) ≤ map F (𝓝 x) := by
  intro V h
  exact mem_of_superset (interior_image c (e.mono (inter_subset_left (t:=F ⁻¹' V)))
    (inter_mem p h)) (by rintro _ ⟨z,⟨_,u⟩,rfl⟩;exact u)

theorem plane_open (c : Continuous F) (e : ∀ x, ∃ U ∈ 𝓝 x, InjOn F U) :
    IsOpenMap F := by
  apply IsOpenMap.of_nhds_le
  intro x
  obtain ⟨U,p,q⟩ := e x
  exact plane_open_at c q p

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
