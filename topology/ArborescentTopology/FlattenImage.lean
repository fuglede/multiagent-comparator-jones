import ArborescentTopology.FlattenClear

/-!
# The planar projection and its height as functions of the spherical data
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

variable {p : Plane}

def lift (p : Plane) (v : Space) (h : ℝ) : Four := orient p ((v.1,h),v.2)

def gap (p : Plane) (v : Space) := denom (lift p v 0)

def outline (p : Plane) (v : Space) := (planar (lift p v 0)).1

theorem lift_apply (p : Plane) (v : Space) (h : ℝ) :
    lift p v h = (((v.1.1+p.1*v.2,v.1.2+p.2*v.2),h),-v.2) := orient_apply _ _

theorem gap_cont (p : Plane) : Continuous (gap p) := by
  apply denom_cont.comp (f:=fun v => lift p v 0)
  simp_rw [lift_apply]
  fun_prop

theorem lift_denom (p : Plane) (v : Space) (h : ℝ) : denom (lift p v h) = gap p v := by
  rw [gap,lift_apply,lift_apply]
  rfl

theorem lift_planar (p : Plane) (v : Space) (h : ℝ) :
    planar (lift p v h) = (outline p v,h/gap p v) := by
  rw [outline,planar,planar,lift_denom,lift_denom,lift_apply,lift_apply]
  rfl

theorem lift_view (p : Plane) (x : RoundThree) (h : 0 < raySize x) :
    lift p (view x) (altitude x) = dilate (raySize x)⁻¹ (orient p x.val) := by
  rw [← orient_scale _ (inv_pos.mpr h).le,lift,altitude,div_eq_inv_mul]
  rfl

theorem Avoids.gap_pos (m : Avoids K p) (P : Projection K n) (x : K) :
    0 < gap p (view x.val) := by
  have v := inv_pos.mpr (show 0 < raySize x.val from P.poles _ x.prop)
  rw [← lift_denom p _ (altitude x.val),lift_view _ _ (P.poles _ x.prop),denom_scale v.le]
  exact mul_pos v (m.positive P x)

theorem picture_at (p : Plane) (P : Projection K n) (x : K) :
    picture p x = (outline p (view x.val),altitude x.val / gap p (view x.val)) := by
  rw [← lift_planar,lift_view _ _ (P.poles _ x.prop),planar_scale (inv_pos.mpr (show 0 < raySize x.val from P.poles _ x.prop))]
  rfl

theorem Avoids.cont (m : Avoids K p) (P : Projection K n) :
    Continuous (picture p : K → Space) := by
  have l : Continuous (fun x : K => orient p x.val.val) := by
    simp_rw [orient_apply];fun_prop
  have b := denom_cont.comp l
  have h (x : K) := (m.positive P x).ne'
  exact ((l.fst.fst.fst.div b h).prodMk (l.fst.fst.snd.div b h)).prodMk
    (l.fst.snd.div b h)

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
