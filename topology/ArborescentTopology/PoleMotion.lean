import ArborescentTopology.StraightTransport
import ArborescentTopology.FlatThree

/-!
# Moving a chosen point of the three-sphere to infinity by quaternion multiplication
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

def leftTurn (p x : Four) : Four :=
  let (a,b,c,d) := (p.1.1.1,p.1.1.2,p.1.2,p.2)
  let (u,v,w,t) := (x.1.1.1,x.1.1.2,x.1.2,x.2)
  (((d*u-a*t-b*w+c*v,d*v-b*t-c*u+a*w),d*w-c*t-a*v+b*u),d*t+a*u+b*v+c*w)

def conjugated (p : Four) : Four := (((-p.1.1.1,-p.1.1.2),-p.1.2),p.2)

theorem leftTurn_norm (p x : Four) :
    Brown.size (leftTurn p x) = Brown.size p * Brown.size x := by
  simp only [Brown.size,leftTurn,squares]
  ring

theorem leftTurn_self (p : RoundThree) : leftTurn p.val p.val = Brown.north.val := by
  have t := (round_iff _).mp p.prop
  unfold squares at t
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext <;> simp only [leftTurn,Brown.north] <;> ring
    simp only [leftTurn,Brown.north]
    ring
  simp only [leftTurn,Brown.north]
  linarith

theorem leftTurn_cancel (p : RoundThree) (x : Four) :
    leftTurn (conjugated p.val) (leftTurn p.val x) = x := by
  have t := (round_iff _).mp p.prop
  unfold squares at t
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext <;> simp only [leftTurn,conjugated]
      · linear_combination x.1.1.1*t
      linear_combination x.1.1.2*t
    simp only [leftTurn,conjugated]
    linear_combination x.1.2*t
  simp only [leftTurn,conjugated]
  linear_combination x.2*t

def toPole (p x : RoundThree) : RoundThree :=
  ⟨leftTurn p.val x.val,(round_iff _).mpr ((leftTurn_norm _ _).trans
    (by rw [show Brown.size p.val = 1 from (round_iff _).mp p.prop,one_mul];exact (round_iff _).mp x.prop))⟩

theorem toPole_inj (p) : Function.Injective (toPole p) := by
  intro x y e
  have u := congrArg (fun z : RoundThree => leftTurn (conjugated p.val) z.val) e
  exact Subtype.ext ((leftTurn_cancel p x.val).symm.trans (u.trans (leftTurn_cancel p y.val)))

theorem toPole_same (p) : toPole p p = Brown.north := Subtype.ext (leftTurn_self p)

theorem toPole_north (x) : toPole Brown.north x = x := by
  apply Subtype.ext
  simp [toPole,leftTurn,Brown.north]

theorem toPole_continuous : Continuous (Function.uncurry toPole) := by
  apply Continuous.subtype_mk
  simp only [leftTurn]
  fun_prop

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
