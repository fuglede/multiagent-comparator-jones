import ArborescentTopology.CablePeriod

/-!
# Resolving all multiple points of a longitude by a small radial displacement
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

variable {F G : Angle → ℝ} {a : ℝ}

def amount (F : Angle → ℝ) (i : I) (z : Angle) := i.val * F z

def thread (r : ℝ) (F G : Angle → ℝ) (a : ℝ) (i : I) (z : Angle) :=
  shell (r+a*amount F i z) (traceLoop (amount F i) (amount G i) z)

theorem thread_cont (r) (p : Continuous F) (q : Continuous G) :
    Continuous (fun z : (I × Angle) × ℝ => thread r F G z.2 z.1.1 z.1.2) := by
  have t {u : Angle → ℝ} (h : Continuous u) :
      Continuous (fun z : (I × Angle) × ℝ => amount u z.1.1 z.1.2) :=
    continuous_fst.fst.subtype_val.mul (h.comp continuous_fst.snd)
  exact shell_cont.comp ((continuous_const.add (continuous_snd.mul (t p))).prodMk
    ((continuous_fst.snd.add (phase_quotient.continuous.comp (t p))).prodMk
      (phase_quotient.continuous.comp (t q))))

theorem thread_begin (r F G a) : thread r F G a 0 = sideCurve r := by
  rw [← shell_parallel]
  funext z
  simp [thread,traceLoop,parallel,amount,phase]

theorem thread_end (r F G z) : thread r F G 0 1 z = shell r (traceLoop F G z) := by
  simp [thread,traceLoop,amount]

theorem shell_radius (k : 0 < r) (z) : SumBall.norm (shell r z).2 = r / 2 :=
  ray_norm (half_pos k) _

theorem thread_inj (h : a ≠ 0) (i : I) (p : ∀ z, 0 < r+a*amount F i z) :
    Function.Injective (thread r F G a i) := by
  intro z y e
  have k := congrArg (fun z : Normal => SumBall.norm z.2) e
  change SumBall.norm (thread r F G a i z).2 = SumBall.norm (thread r F G a i y).2 at k
  rw [thread,thread,shell_radius (p z),shell_radius (p y)] at k
  have u : amount F i z = amount F i y := mul_left_cancel₀ h (by linarith)
  have w : z + phase (amount F i z) = y + phase (amount F i y) := congrArg Prod.fst e
  rw [u] at w
  exact add_right_cancel w

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
