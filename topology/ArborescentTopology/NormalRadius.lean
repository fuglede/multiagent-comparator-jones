import ArborescentTopology.AngleUnits

/-!
# Radial coordinates on a punctured tube and the degree along its core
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

variable {a b d m n : ℤ} {w : Torus → Angle} {v : Normal}

def radius (v : Normal) := 2 * SumBall.norm v.2

def ontoTorus (v : Normal) := (v.1,bearing v)

theorem radius_cont : Continuous radius := continuous_const.mul (norm_continuous.comp continuous_snd)

theorem radius_pos (h : v ∈ punctured) : 0 < radius v :=
  mul_pos zero_lt_two (Winding.norm_pos ((punctured_iff _).mp h))

theorem radius_zero (z) : radius (core z) = 0 := by simp [radius,core,SumBall.norm]

theorem radius_back (k : 0 < r) (z) : radius (shell r z) = r := by
  rw [radius,shell_radius k,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem onto_cont : ContinuousOn ontoTorus punctured :=
  continuous_fst.continuousOn.prodMk bearing_cont

theorem onto_shell (k : 0 < r) (z) : ontoTorus (shell r z) = z :=
  Prod.ext rfl (bearing_shell k z)

theorem shell_onto (h : v ∈ punctured) : shell (radius v) (ontoTorus v) = v := by
  have k := (punctured_iff _).mp h
  have j := Winding.norm_pos k
  refine Prod.ext rfl ?_
  change Winding.ray (2*SumBall.norm v.2/2) (arg v.2-east+east) = v.2
  rw [sub_add_cancel,show 2*SumBall.norm v.2/2=SumBall.norm v.2 by ring,Winding.ray,arg_eq k]
  ext <;> simp only [unitVec] <;> field_simp

def readCore (f : Normal → Normal) (r : ℝ) (z : Torus) := (f (shell r z)).1

theorem Transition.core_class (p : Transition U e f) (g : Contains U r) (k : 0 < r) :
    SameClass (readCore f r) (e ∘ Prod.fst) := by
  let L (u : I × Torus) := shell ((1-u.1.val)*r) u.2
  have c : Continuous L := shell_cont.comp
    (((continuous_const.sub continuous_fst.subtype_val).mul continuous_const).prodMk continuous_snd)
  have w (u : I × Torus) : L u ∈ U :=
    g _ ⟨mul_nonneg (sub_nonneg.mpr u.1.prop.2) k.le,
      mul_le_of_le_one_left k.le (sub_le_self 1 u.1.prop.1)⟩ _
  refine SameClass.homotopy (fun u => (f (L u)).1) (p.cont.comp_continuous c w).fst ?_ ?_
  · intro z
    simp [L,readCore]
  intro z
  simp [L,shell_zero,p.fixes]
  rfl

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
