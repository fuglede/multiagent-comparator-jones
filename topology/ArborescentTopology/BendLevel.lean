import ArborescentTopology.BendPeak

/-!
# Extend motions in horizontal slices to an ambient isotopy of three-space
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

def lift (H : Isotopy Plane) {r : ℝ → I} (c : Continuous r) : Isotopy Space :=
  motion
    (fun t x => (H.atTime (t * r x.2) x.1,x.2))
    (fun t x => ((H.atTime (t * r x.2)).symm x.1,x.2))
    ((H.forward.comp (show Continuous (fun z : I × Space =>
      (z.1 * r z.2.2,z.2.1)) by fun_prop)).prodMk continuous_snd.snd)
    ((H.backward.comp (show Continuous (fun z : I × Space =>
      (z.1 * r z.2.2,z.2.1)) by fun_prop)).prodMk continuous_snd.snd)
    (fun _ _ => Prod.ext (Homeomorph.symm_apply_apply _ _) rfl)
    (fun _ _ => Prod.ext (Homeomorph.apply_symm_apply _ _) rfl)

def pin (b : Bool) (t : I) := sign b * (1+t.val)

def level (b : Bool) (r : ℝ) : I := projIcc 0 1 zero_le_one (sign b*r - 1)

theorem level_cont (b) : Continuous (level b) :=
  continuous_projIcc.comp (by fun_prop)

theorem pin_level (b t) : level b (pin b t) = t := by
  have v : sign b * pin b t - 1 = t.val := by cases b <;> simp [pin,sign]
  rw [level,v,projIcc_of_mem _ t.prop]

theorem other_level {b a} (e : b ≠ a) (t) : level b (pin a t) = 0 := by
  have v : sign b * pin a t - 1 ≤ 0 := by
    cases b <;> cases a <;> first | contradiction | simp [pin,sign];linarith [t.prop.1]
  exact projIcc_of_le_left _ v

theorem middle_level {r : ℝ} (h : |r| ≤ 1) (b) : level b r = 0 := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have v : sign b * r - 1 ≤ 0 := by cases b <;> simp [sign] <;> linarith
  exact projIcc_of_le_left _ v

def ends (H : Bool → Isotopy Plane) :=
  (lift (H true) (level_cont true)).compose (lift (H false) (level_cont false))

theorem ends_apply (H t x) : (ends H).atTime t x =
    ((H true).atTime (t * level true x.2)
      ((H false).atTime (t * level false x.2) x.1),x.2) := rfl

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
