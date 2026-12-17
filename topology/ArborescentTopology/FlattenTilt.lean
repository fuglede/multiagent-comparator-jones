import ArborescentTopology.FlattenPole

/-!
# Using a common reflection and moving a free viewing point to the stereographic pole
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

def flip (x : Four) : Four := (x.1,-x.2)

theorem flip_unit (p : RoundThree) : euclidean.length (flip p.val) = 1 := by
  rw [round_iff]
  simpa only [flip,neg_sq] using (round_iff _).mp p.prop

def mirror : RoundThree ≃ₜ RoundThree where
  toFun p := ⟨_,flip_unit p⟩
  invFun p := ⟨_,flip_unit p⟩
  left_inv p := Subtype.ext (Prod.ext rfl (neg_neg _))
  right_inv p := Subtype.ext (Prod.ext rfl (neg_neg _))
  continuous_toFun := by unfold flip;fun_prop
  continuous_invFun := by unfold flip;fun_prop

def tilt (q : Plane) (t : I) (x : Four) : Four :=
  (((x.1.1.1 - t.val*q.1*x.2,x.1.1.2 - t.val*q.2*x.2),x.1.2),x.2)

theorem tilt_cont (q : Plane) : Continuous (Function.uncurry (tilt q)) := by
  unfold Function.uncurry tilt
  fun_prop

theorem tilt_change (q : Plane) (t : I) : Change (tilt q t) := by
  have inv (p : Plane) (x) : tilt (-p) t (tilt p t x) = x := by
    ext <;> simp [tilt]
  refine ⟨?_,Function.LeftInverse.injective (inv q),fun x => ⟨tilt (-q) t x,?_⟩⟩
  · intro l _ x
    ext <;> simp only [tilt,dilate,times] <;> ring
  simpa using inv (-q) x

theorem tilt_start (q : Plane) (x : Four) : tilt q 0 x = x := by simp [tilt]

def orient (q : Plane) (x : Four) := tilt q 1 (flip x)

theorem orient_apply (q : Plane) (x : Four) :
    orient q x = (((x.1.1.1+q.1*x.2,x.1.1.2+q.2*x.2),x.1.2),-x.2) := by
  simp [orient,tilt,flip]

theorem orient_scale (q : Plane) (l : 0 ≤ a) (x : Four) :
    orient q (dilate a x) = dilate a (orient q x) := by
  have v : flip (dilate a x) = dilate a (flip x) := by simp [flip,dilate]
  rw [orient,v,(tilt_change q 1).scale a l]
  rfl

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
