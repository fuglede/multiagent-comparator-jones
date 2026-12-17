import ArborescentTopology.PoleShadow

/-!
# A vertical ray in the chart closes at the point at infinity
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

open Brown

variable {x y p : RoundThree} {D : Plan α}

def rayLength (a : Space) (t : ℝ) :=
  (1 + a.1.1^2 + a.1.2^2)*(1-t)^2 + (t + (1-t)*a.2)^2

theorem ray_pos (a : Space) (t) : 0 < rayLength a t := by
  by_cases b : t = 1
  · simp [rayLength,b]
  have z : 0 < (1-t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm b))
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) z) (sq_nonneg _)

def rayCoords (a : Space) (t : ℝ) : Four :=
  let v := 1-t
  let w := rayLength a t
  (((2*a.1.1*v^2/w,2*a.1.2*v^2/w),2*(t+v*a.2)*v/w),1-2*v^2/w)

def abovePoint (a : Space) (t : ℝ) : Space := (a.1,(t+(1-t)*a.2)/(1-t))

theorem ray_embed (a : Space) {t} (e : t ≠ 1) :
    rayCoords a t = (Brown.embedPt (abovePoint a t)).val := by
  have b := sub_ne_zero.mpr e.symm
  have l := (ray_pos a t).ne'
  have r : Brown.base (abovePoint a t) = rayLength a t / (1-t)^2 := by
    unfold Brown.base abovePoint rayLength
    simp only
    field_simp
    ring
  simp only [rayCoords,Brown.embedPt,r]
  simp only [abovePoint]
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext <;> simp only <;> field_simp
    simp only
    field_simp
  simp only
  field_simp

def rayPath (a : Space) (t : ℝ) : RoundThree :=
  ⟨rayCoords a t,by
    by_cases b : t = 1
    · rw [b,show rayCoords a 1 = Brown.north.val by simp [rayCoords,rayLength,Brown.north]]
      exact Brown.north.prop
    rw [ray_embed a b]
    exact (Brown.embedPt _).prop⟩

theorem ray_continuous (a) : Continuous (rayPath a) := by
  have g : Continuous (rayLength a) := by unfold rayLength;fun_prop
  apply Continuous.subtype_mk
  change Continuous (fun t => rayCoords a t)
  simp only [rayCoords]
  fun_prop (disch:=intros;exact (ray_pos _ _).ne')

theorem ray_zero (a) : rayPath a 0 = Brown.embedPt a := by
  apply Subtype.ext
  change rayCoords a 0 = _
  rw [ray_embed a zero_ne_one]
  simp [abovePoint]

theorem ray_one (a) : rayPath a 1 = Brown.north := by
  apply Subtype.ext
  simp [rayPath,rayCoords,rayLength,Brown.north]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
