import ArborescentTopology.CableCarry

/-!
# The boundary tori of sufficiently small normal disks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

variable {U : Set Normal} {e : Angle ≃ₜ Angle} {f : Normal → Normal}

open Winding

def east := arg (1,0)

def shell (r : ℝ) (x : Torus) : Normal := (x.1,ray (r/2) (x.2+east))

def parallel (z : Angle) : Torus := (z,0)

theorem east_vector : vector east = (2,0) := by
  have t : ((1,0) : Plane) ≠ 0 := by simp
  rw [east,arg_eq t]
  norm_num [unitVec,SumBall.norm]

theorem shell_parallel (r) : shell r ∘ parallel = sideCurve r := by
  funext z
  simp [shell,parallel,Winding.ray,east_vector,sideCurve]

theorem shell_zero (x) : shell 0 x = core x.1 := by
  simp [shell,core,Winding.ray]

theorem shell_cont : Continuous (Function.uncurry shell) :=
  continuous_snd.fst.prodMk (ray_cont.comp ((continuous_fst.div_const 2).prodMk
    (continuous_snd.snd.add continuous_const)))

theorem shell_at (r) : Continuous (shell r) :=
  shell_cont.comp (continuous_const.prodMk continuous_id)

theorem shell_off (k : 0 < r) (x) : shell r x ∈ punctured :=
  (punctured_iff _).mpr (Winding.ray_ne (half_pos k) _)

theorem shell_inj (k : 0 < r) : Function.Injective (shell r) := by
  intro x y g
  have h := congrArg (fun z : Normal => arg z.2) g
  simp only [shell,arg_ray (half_pos k),add_left_inj] at h
  exact Prod.ext (congrArg (fun z : Normal => z.1) g) h

def Contains (U : Set Normal) (r : ℝ) := ∀ t ∈ Icc 0 r, ∀ z, shell t z ∈ U

theorem Contains.room (p : Contains U r) : Room U r := by
  intro t h z
  rw [← shell_parallel]
  exact p t h _

theorem small_torus (p : IsOpen U) (t : ∀ z, core z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Contains U r := by
  have g : IsOpen {z : Torus × ℝ | shell z.2 z.1 ∈ U} := p.preimage
    (shell_cont.comp (continuous_snd.prodMk continuous_fst))
  obtain ⟨r,k,l⟩ := tube g (fun y => by
    change shell 0 y ∈ U
    rw [shell_zero]
    exact t _)
  exact ⟨r,k,fun s h z => l z s ⟨(neg_nonpos.mpr k.le).trans h.1,h.2⟩⟩

theorem Contains.maps (p : Contains U r) (k : 0 < r) :
    MapsTo (shell r) univ (U ∩ punctured) :=
  fun x _ => ⟨p r ⟨k.le,le_rfl⟩ x,shell_off k x⟩

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
