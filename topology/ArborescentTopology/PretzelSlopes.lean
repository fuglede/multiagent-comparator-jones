import ArborescentTopology.ReadClosure

/-!
# Identifying the three original tangles with the signed rational slopes
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Ball Extremal

def integral (n : ℤ) := openClass (slope ⟨1,n⟩)

theorem integer_collared (n : ℤ) : Collared (slope ⟨1,n⟩) := by
  have v := collared_flat.marking (M.twist n) ⟨0,0⟩ (by simp [M.det,M.twist])
  change Collared (action _ _ (slope ⟨1,0⟩)) at v
  rw [action_slope _ _ _ (by simp [M.det,M.twist])] at v
  simpa [M.act,M.twist] using v

theorem integer_tile (b) : integral (exponent b) = openClass (crossing b) := by
  have p := single_crossing b
  change Relative (action _ _ (slope ⟨1,0⟩)) _ at p
  rw [action_slope _ _ _ (by simp [M.det,M.twist])] at p
  simpa [M.act,M.twist,integral] using open_iff.mpr p

theorem integer_next (n : ℤ) (b : Bool) :
    integral (n+exponent b) = integral n * openClass (crossing b) := by
  have p := twist_crossing (integer_collared n) b
  rw [action_slope _ _ _ (by simp [M.det,M.twist])] at p
  simpa [M.act,M.twist,integral,add_comm,class_join] using open_iff.mpr p

theorem tilt_integer {n : ℤ} {A : Set Ball} (h : integral n = openClass A) :
    Relative (slope ⟨n,-1⟩) (tilt '' A) := by
  have v := tilt_relative (open_iff.mp h)
  rw [action_slope _ _ _ (by decide)] at v
  simpa [M.turn,M.act] using v

theorem odd_slopes (i) :
    Relative (slope ⟨if i then 5 else 3,-1⟩) (tilt '' openBraid (Wing.track i)) := by
  apply tilt_integer
  rw [Wing.read]
  have u := integer_next 1 false
  have v := integer_next 2 false
  have w := integer_next 3 false
  have x := integer_next 4 false
  have y := integer_tile false
  norm_num [exponent] at u v w x y
  cases i
  · rw [Wing.countWord,ite_eq_right (by decide),ite_eq_right (by decide),v,u,y]
  rw [Wing.countWord,ite_eq_left rfl,ite_eq_left rfl,x,w,v,u,y]

theorem even_slope : Relative (slope ⟨2,1⟩) (tilt '' openBraid Roof.track) := by
  rw [slope_sign (d := ⟨2,1⟩) (e := ⟨-2,-1⟩) (Or.inr rfl)]
  apply tilt_integer
  rw [Roof.read]
  have u := integer_next (-1) true
  have v := integer_tile true
  norm_num [exponent] at u v
  rw [u,v]

theorem original_signed : Ambient (Signed (-1)) original :=
  (SumBall.cycle ..).trans (numerator_relative (join_relative (odd_slopes false) (odd_slopes true)) even_slope)

end Jones.Arborescent.Pillow.Geometry.Weave
