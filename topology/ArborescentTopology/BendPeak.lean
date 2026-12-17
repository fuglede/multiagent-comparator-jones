import ArborescentTopology.BendPoint

/-!
# Match two caps with the same base by a height-dependent motion
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

structure Peak (f : Bool → I → Plane) : Prop where
  cont : ∀ i, Continuous (f i)
  apart : ∀ t, t ≠ 1 → f false t ≠ f true t
  meet : f false 1 = f true 1

variable {f g : Bool → I → Plane}

theorem Peak.diff (c : Peak f) : Vanishes (f true - f false) where
  cont := (c.cont _).sub (c.cont _)
  tip := sub_eq_zero.mpr c.meet.symm
  away t k := sub_ne_zero.mpr (c.apart t k).symm

def translation {a : I → Plane} (c : Continuous a) : Isotopy Plane :=
  motion (fun t x => x + a t) (fun t x => x - a t)
    (continuous_snd.add (c.comp continuous_fst))
    (continuous_snd.sub (c.comp continuous_fst))
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _)

def matchPeak (c : Peak f) (d : Peak g) : Isotopy Plane :=
  (translation (d.cont false)).compose
    ((pivot c.diff d.diff).compose (translation (c.cont false).neg))

theorem matchPeak_apply (c : Peak f) (d : Peak g) (t x) :
    (matchPeak c d).atTime t x =
      (pivot c.diff d.diff).atTime t (x - f false t) + g false t := by
  rw [sub_eq_add_neg x]
  rfl

theorem matchPeak_base (c : Peak f) (d : Peak g) (e : ∀ i, f i 0 = g i 0) (x) :
    (matchPeak c d).atTime 0 x = x := by
  have h : (f true - f false) 0 = (g true - g false) 0 := by simp [e]
  rw [matchPeak_apply,pivot_start c.diff d.diff h,e,sub_add_cancel]

theorem matchPeak_leg (c : Peak f) (d : Peak g) (i t) :
    (matchPeak c d).atTime t (f i t) = g i t := by
  rw [matchPeak_apply]
  cases i
  · rw [sub_self,pivot_zero,zero_add]
  exact (congrArg (· + g false t) (pivot_match c.diff d.diff t)).trans
    (sub_add_cancel _ _)

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
