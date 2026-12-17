import ArborescentTopology.LocalSense

/-!
# Orientation of the planar charts in all the elementary drawings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

theorem mix_off {x y : Plane} (k : x ≠ 0)
    (e : ∀ r : ℝ, 0 ≤ r → y ≠ (-r) • x) (t : I) : mix t x y ≠ 0 := by
  intro h
  rcases t.prop.1.eq_or_lt with q|q
  · have j : t = 0 := Subtype.ext q.symm
    rw [j,mix_zero] at h
    exact k h
  have a : (t:ℝ) • y = -((1-(t:ℝ)) • x) := eq_neg_of_add_eq_zero_right h
  apply e ((t:ℝ)⁻¹*(1-(t:ℝ))) (mul_nonneg (inv_pos.mpr q).le (sub_nonneg.mpr t.prop.2))
  rw [neg_smul,mul_smul]
  exact (inv_smul_smul₀ q.ne' y).symm.trans ((congrArg ((t:ℝ)⁻¹ • ·) a).trans (smul_neg ..))

theorem test (h : ∀ x : Plane, x ≠ 0 → ∀ r : ℝ, 0 ≤ r → F x - F 0 ≠ (-r) • x) :
    reverses F = false :=
  local_test (Eventually.of_forall fun x k => mix_off k (h x k))

theorem half (i : Bool) : reverses (halfMap i) = false := by
  apply test
  rintro ⟨x,y⟩ k r b eq
  have h := Prod.mk.inj (show ((x + sign i * (1-|y|))/2 - (0 + sign i * (1-|0|))/2,y-0) =
    (-r*x,-r*y) from eq)
  have w : y = 0 := (mul_eq_zero.mp (show (1+r)*y=0 by linarith [h.2])).resolve_left
    (by linarith)
  subst y
  have z : x = 0 := (mul_eq_zero.mp (show (1+2*r)*x = 0 by linarith [h.1])).resolve_left
    (by linarith)
  exact k (Prod.ext z rfl)

theorem quarter : reverses Screen.turn = false := by
  apply test
  rintro ⟨x,y⟩ k r _ e
  have h : y = -r*x := by simpa [Screen.turn] using congrArg Prod.fst e
  have m : -x = -r*y := by simpa [Screen.turn] using congrArg Prod.snd e
  have b := (mul_eq_zero.mp (show (1+r*r)*x = 0 by rw [h] at m;linarith)).resolve_left
    (by nlinarith [sq_nonneg r])
  exact k (Prod.ext b (by rw [h,b,mul_zero];rfl))

theorem chart : reverses localPlane = false := by
  apply test
  rintro ⟨x,y⟩ k r a e
  have h : y/12 = -r*y := by simpa [localPlane] using congrArg Prod.snd e
  have m : x*band y = -r*x := by simpa [localPlane] using congrArg Prod.fst e
  have j := (mul_eq_zero.mp (show (1+12*r)*y = 0 by linarith)).resolve_left (by linarith)
  have b := (mul_eq_zero.mp (show (band y + r)*x = 0 by linarith)).resolve_left
    (by linarith [band_pos y])
  exact k (Prod.ext b j)

theorem widen_parity : reverses squareMap.symm = false := by
  apply test
  intro p k r a h
  obtain ⟨i,j,x,y,c,d,rfl⟩ := signed_plane p
  have g : squareMap.symm 0 = 0 := by ext <;> simp [squareMap,widen,clamp]
  rw [g,sub_zero] at h
  change widen _ = _ at h
  rw [widen_signed i j c d] at h
  have b := Prod.mk.inj (show _ = (-r*(sign i*x),-r*(sign j*y)) from h)
  have q (z) : sign z ≠ 0 := by cases z <;> norm_num [sign]
  have u := mul_left_cancel₀ (q i) (show sign i * (x+min x y) = sign i * (-r*x) from
    b.1.trans (by ring))
  have v := mul_left_cancel₀ (q j) (show sign j * (y+min x y) = sign j * (-r*y) from
    b.2.trans (by ring))
  have l := le_min c d
  have m : x = 0 := by nlinarith
  have n : y = 0 := by nlinarith
  exact k (by rw [m,n,mul_zero,mul_zero];rfl)

theorem flip (i j) : reverses (flipPlane i j) = (i ^^ j) := by
  have h : reverses (flipPlane true true) = false := by
    have e : Screen.turn.trans Screen.turn = flipPlane true true := by
      ext z <;> rfl
    rw [← e,product,quarter];rfl
  cases i <;> cases j
  · exact (preserved _).mpr identity
  · have e : (flipPlane true true).trans (flipPlane true false) = flipPlane false true := by
      ext z <;> simp [flipPlane,reflectAxis]
    rw [← e,product,mirror,h]
  · exact mirror
  exact h

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
