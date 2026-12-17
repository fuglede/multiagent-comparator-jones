import ArborescentTopology.FlattenImage

/-!
# Recovering a spherical direction and comparing crossing heights
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

variable {p : Plane} {v w : Space}

def axial (z : Plane) := (1-z.1^2-z.2^2)/2

def decode (p z : Plane) : Space :=
  ((z.1-p.1*axial z,z.2-p.2*axial z),axial z)

theorem outline_apply (p : Plane) (v : Space) :
    outline p v = ((v.1.1 + p.1*v.2)/gap p v, (v.1.2 + p.2*v.2)/gap p v) := by
  rw [outline,planar,lift_denom,lift_apply]
  rfl

theorem axial_gap (h : 0 < gap p v) : gap p v * axial (outline p v) = v.2 := by
  have b := identity (lift p v 0)
  rw [lift_denom,lift_apply] at b
  simp only at b
  rw [axial,outline_apply]
  dsimp only
  field_simp
  linear_combination -b

theorem decode_eq (h : 0 < gap p v) :
    times (gap p v) (decode p (outline p v)) = v := by
  refine Prod.ext (Prod.ext ?_ ?_) (axial_gap h)
  · change gap p v * ((outline p v).1 - p.1 * axial (outline p v)) = _
    rw [mul_sub,mul_left_comm _ p.1,axial_gap h,outline_apply]
    dsimp only
    rw [mul_div_cancel₀ _ h.ne',add_sub_cancel_right]
  change gap p v * ((outline p v).2 - p.2 * axial (outline p v)) = _
  rw [mul_sub,mul_left_comm _ p.2,axial_gap h,outline_apply]
  dsimp only
  rw [mul_div_cancel₀ _ h.ne',add_sub_cancel_right]

theorem outline_inj (h : 0 < gap p v) (k : 0 < gap p w)
    (a : gauge v = 1) (b : gauge w = 1) (e : outline p v = outline p w) : v = w := by
  have l := decode_eq h
  rw [e] at l
  have d := congrArg gauge l
  have g := congrArg gauge (decode_eq k)
  rw [gauge_times _ h.le,a] at d
  rw [gauge_times _ k.le,b] at g
  have m : gauge (decode p (outline p w)) ≠ 0 := by
    intro q;rw [q,mul_zero] at d;exact zero_ne_one d
  have t := mul_right_cancel₀ m (d.trans g.symm)
  rw [t,decode_eq k] at l
  exact l.symm

theorem Avoids.same (m : Avoids K p) (P : Projection K n) (x y : K) :
    (picture p x).1 = (picture p y).1 ↔ view x.val = view y.val := by
  rw [picture_at _ P,picture_at _ P]
  exact ⟨outline_inj (m.gap_pos P x) (m.gap_pos P y) (P.unit _ x.prop) (P.unit _ y.prop),
    congrArg (outline p)⟩

theorem Avoids.above (m : Avoids K p) (P : Projection K n) (D : Crossings K n) (i : Fin n) :
    (picture p (D.lo i)).2 < (picture p (D.hi i)).2 := by
  rw [picture_at _ P,picture_at _ P,D.same]
  exact div_lt_div_of_pos_right (D.above i) (m.gap_pos P _)

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
