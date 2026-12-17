import ArborescentTopology.BendInfinity

/-!
# Vertical affine changes of coordinates depending continuously on the plane
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

variable {a b : Plane → ℝ}

def vertical (a b : Plane → ℝ) (x : Space) := (x.1,a x.1*x.2 + b x.1)

def stretch (a : Plane → ℝ) (t : I) (x : Plane) := (1-t.val) + t.val*a x

theorem stretch_pos (p : ∀ x, 0 < a x) (t : I) (x : Plane) : 0 < stretch a t x := by
  rcases t.prop.1.eq_or_lt with k|k
  · simp [stretch,← k]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.prop.2) (mul_pos k (p x))

def affine (c : Continuous a) (d : Continuous b) (p : ∀ x, 0 < a x) : Space ≃ₜ Space where
  toFun := vertical a b
  invFun x := (x.1,(x.2-b x.1)/a x.1)
  left_inv x := Prod.ext rfl (by
    simp only [vertical,add_sub_cancel_right]
    exact mul_div_cancel_left₀ _ (p _).ne')
  right_inv x := Prod.ext rfl (by
    simp only [vertical,mul_div_cancel₀ _ (p _).ne',sub_add_cancel])
  continuous_toFun := by unfold vertical;fun_prop
  continuous_invFun := by fun_prop (disch := exact fun x => (p _).ne')

def scales (c : Continuous a) (d : Continuous b) (p : ∀ x, 0 < a x) : Isotopy Space where
  atTime t := affine (a:=stretch a t) (b:=fun x => t.val*b x)
    (by unfold stretch;fun_prop) (by fun_prop) (stretch_pos p _)
  forward := by
    change Continuous (fun z : I × Space =>
      (z.2.1,stretch a z.1 z.2.1*z.2.2+z.1.val*b z.2.1))
    unfold stretch;fun_prop
  backward := by
    change Continuous (fun z : I × Space =>
      (z.2.1,(z.2.2-z.1.val*b z.2.1)/stretch a z.1 z.2.1))
    have v : Continuous (fun z : I × Space => stretch a z.1 z.2.1) :=
      by unfold stretch;fun_prop
    exact continuous_snd.fst.prodMk ((continuous_snd.snd.sub
      (continuous_fst.subtype_val.mul (d.comp continuous_snd.fst))).div
        v (fun z => (stretch_pos p _ _).ne'))

theorem scale_ambient (c : Continuous a) (d : Continuous b) (p : ∀ x, 0 < a x)
    (S : Set Space) : Ambient S (vertical a b '' S) := by
  refine ⟨scales c d p,fun x => ?_,image_congr (fun x _ => ?_)⟩
  · change vertical (stretch a 0) (fun u => ((0:I):ℝ)*b u) x = x
    simp [vertical,stretch]
  change vertical (stretch a 1) (fun u => ((1:I):ℝ)*b u) x = _
  simp [vertical,stretch]

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
