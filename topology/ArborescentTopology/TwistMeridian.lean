import ArborescentTopology.TwistDegree

/-!
# Linear coordinates on either half of the transverse meridian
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

theorem east_pos : east = phase (1/2) := by
  apply vector_inj
  have q : phase (1/2) = theta true false 1 := rfl
  rw [east_vector,q,vector,rim_apply]
  norm_num [meridian,sign,bit]

theorem meridian_left (b : Bool) (p : 0 ≤ x) (q : x ≤ 1/2) :
    vector (phase (sign b * x) + east) = (2*(1-2*x),sign b * (2*x)) := by
  let v : I := ⟨1-2*x,by constructor <;> linarith⟩
  have j : phase (sign b * x) + east = theta true b v := by
    rw [east_pos]
    change phase (sign b * x + 1/2) = phase (SumBall.position b v)
    cases b <;> congr 1 <;> simp [v,sign,SumBall.position] <;> ring
  rw [j,vector,rim_apply]
  cases b <;> apply Prod.ext <;> norm_num [v,meridian,sign,bit]

theorem meridian_right (b : Bool) (p : 1/2 ≤ x) (q : x ≤ 1) :
    vector (phase (sign b * x) + east) = (2*(1-2*x),sign b * (2*(1-x))) := by
  let v : I := ⟨2*x-1,by constructor <;> linarith⟩
  have j : phase (sign b * x) + east = theta false b v := by
    rw [east_pos]
    change phase (sign b*x + 1/2) = phase (-SumBall.position b v)
    cases b
    · exact phase_iff.mpr ⟨0,by simp [v,sign,SumBall.position];ring⟩
    exact phase_iff.mpr ⟨1,by simp [v,sign,SumBall.position];ring⟩
  rw [j,vector,rim_apply]
  cases b <;> apply Prod.ext <;> norm_num [v,meridian,sign,bit]
  all_goals ring

theorem meridian_run (b : Bool) (p : 0 ≤ x) (q : x ≤ 1) :
    vector (phase (sign b * x) + east) = (2*(1-2*x),sign b * (2*min x (1-x))) := by
  rcases le_total x (1/2) with t|t
  · rw [min_eq_left (by linarith),meridian_left b p t]
  rw [min_eq_right (by linarith),meridian_right b t q]

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
