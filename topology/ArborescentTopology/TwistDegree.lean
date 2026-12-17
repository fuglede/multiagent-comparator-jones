import ArborescentTopology.CableCenteredPath

/-!
# Reading a framing degree from the endpoint difference of a real lift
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

open Winding

variable {F : Angle → Angle} {n : ℤ}

namespace Twists

variable {x y u : ℝ} {m : ℕ} {t : Fin m → Bool}

def circular (f : ℝ → ℝ) : Angle → Angle :=
  AddCircle.liftIco 2 0 (phase ∘ f)

theorem circular_at (f) (p : x ∈ Ico (0:ℝ) 2) : circular f (phase x) = phase (f x) :=
  AddCircle.liftIco_zero_coe_apply p

theorem circular_cont {f : ℝ → ℝ} (p : Continuous f) (q : f 2 = f 0 + 2*n) :
    Continuous (circular f) := by
  apply AddCircle.liftIco_zero_continuous _ (phase_quotient.continuous.comp p).continuousOn
  exact (phase_iff.mpr ⟨n,q⟩).symm

theorem fundamental (z : Angle) : ∃ x ∈ Ico (0:ℝ) 2, phase x = z := by
  let i := AddCircle.equivIco (2:ℝ) 0 z
  exact ⟨i.val,by simpa using i.prop,AddCircle.coe_equivIco ..⟩

theorem degree {f : ℝ → ℝ} (p : Continuous f) (q : f 2 = f 0 + 2*n) :
    SameClass (circular f) (fun z => n • z) := by
  let l (x : ℝ) := f x - n*x
  have b : l 0 = l 2 := by simp [l,q];ring
  refine ⟨AddCircle.liftIco 2 0 l,
    AddCircle.liftIco_zero_continuous b (p.sub (continuous_const.mul continuous_id)).continuousOn,?_⟩
  intro z
  obtain ⟨x,h,rfl⟩ := fundamental z
  rw [circular_at f h,show AddCircle.liftIco 2 0 l (phase x) = l x from
    AddCircle.liftIco_zero_coe_apply h]
  change phase (f x) - phase (n*x) = phase (f x) - n • phase x
  rw [← zsmul_eq_mul]
  exact congrArg (phase (f x) - ·) (AddCircle.coe_zsmul _)

theorem centered_degree {f : ℝ → ℝ} (p : Continuous f) (q : f 2 = f 0 + 2*n)
    (A : Frame) (k : 0 < r) :
    Deforms (A.place ∘ centered r (circular f)) ((A.twist n).twin r) :=
  A.centered (degree p q) k

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
