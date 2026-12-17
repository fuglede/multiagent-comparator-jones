import ArborescentTopology.NormalUnit

/-!
# Integral changes of framing extended over the core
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

def shearAngle (n : ℤ) (z : Torus) : Torus := (z.1,z.2 + n • z.1)

theorem shearAngle_cont (n) : Continuous (shearAngle n) :=
  continuous_fst.prodMk (continuous_snd.add (continuous_fst.zsmul n))

def turn (n : ℤ) (v : Normal) := shell (radius v) (shearAngle n (ontoTorus v))

theorem turn_core (n z) : turn n (core z) = core z := by
  rw [turn,radius_zero,shell_zero]
  rfl

theorem turn_shell (n z) (k : 0 ≤ r) : turn n (shell r z) = shell r (shearAngle n z) := by
  rcases k.eq_or_lt with h|h
  · rw [← h,shell_zero,shell_zero,turn_core]
    rfl
  rw [turn,radius_back h,onto_shell h]

theorem turn_radius (n v) : radius (turn n v) = radius v := by
  by_cases t : v ∈ punctured
  · rw [turn,radius_back (radius_pos t)]
  obtain ⟨z,rfl⟩ := not_not.mp t
  rw [turn_core]

theorem turn_bearing (n) (k : v ∈ punctured) :
    bearing (turn n v) = bearing v + n • v.1 := by
  rw [turn,bearing_shell (radius_pos k)]
  rfl

theorem turn_cancel (n v) : turn (-n) (turn n v) = v := by
  by_cases t : v ∈ punctured
  · rw [turn,turn_radius,turn,onto_shell (radius_pos t)]
    rw [show shearAngle (-n) (shearAngle n (ontoTorus v)) = ontoTorus v by simp [shearAngle]]
    exact shell_onto t
  obtain ⟨z,rfl⟩ := not_not.mp t
  rw [turn_core,turn_core]

theorem radius_bound (v) : dist (v : Normal).2 0 ≤ radius v := by
  simp only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff,
    radius,SumBall.norm]
  constructor <;> linarith [abs_nonneg v.2.1,abs_nonneg v.2.2]

theorem turn_cont (n) : Continuous (turn n) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases h : v ∈ punctured
  · have g : IsOpen punctured := (isCompact_range core_cont).isClosed.isOpen_compl
    exact shell_cont.continuousAt.comp (radius_cont.continuousAt.prodMk
      ((shearAngle_cont n).continuousAt.comp (onto_cont.continuousAt (g.mem_nhds h))))
  obtain ⟨z,rfl⟩ := not_not.mp h
  have t : ContinuousAt (fun v => (turn n v).2) (core z) := by
    unfold ContinuousAt
    simp only [turn_core]
    apply Metric.tendsto_nhds.mpr
    intro ε l
    have d : radius (core z) < ε := by rwa [radius_zero]
    filter_upwards [radius_cont.continuousAt (gt_mem_nhds d)] with v p
    exact (radius_bound (turn n v)).trans_lt (by rwa [turn_radius])
  exact continuousAt_fst.prodMk t

def twistHomeo (n : ℤ) : Normal ≃ₜ Normal where
  toFun := turn n
  invFun := turn (-n)
  left_inv := turn_cancel n
  right_inv := fun v => by simpa only [neg_neg] using turn_cancel (-n) v
  continuous_toFun := turn_cont _
  continuous_invFun := turn_cont _

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
