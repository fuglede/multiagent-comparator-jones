import ArborescentTopology.HemisphereView

/-!
# Radial adjustment for central projection in each height slice
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

attribute [local irreducible] Ball.pt wedge

def radius (p : Plane) := |p.1| + |p.2|

theorem radius_cont : Continuous radius := by unfold radius; fun_prop

theorem radius_eq (p : Plane) : radius p = 1 - gap p := by unfold radius gap; ring

theorem radius_nonneg (p : Plane) : 0 ≤ radius p := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem radius_at (x : Ball) : radius (xy x) ≤ 1 - |alt x| := by
  rw [radius_eq]
  linarith [bound x]

def mult (t : ℝ) (p : Plane) : Plane := (t * p.1, t * p.2)

theorem radius_mult {t : ℝ} (h : 0 ≤ t) (p : Plane) :
    radius (mult t p) = t * radius p := by
  simp only [mult, radius, abs_mul, abs_of_nonneg h, mul_add]

def locate (p : Plane) (z : ℝ) (h : radius p ≤ 1 - |z|) : Ball :=
  wedge ⟨(p.1, -2 * p.2, z), by
    simp only [norm, abs_mul, abs_neg, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    unfold radius at h
    linarith⟩

theorem locate_xy (p : Plane) (z : ℝ) (h : radius p ≤ 1 - |z|) :
    xy (locate p z h) = p := by
  rw [locate, xy_wedge]
  exact Prod.ext rfl (by dsimp only; ring)

theorem locate_alt (p : Plane) (z : ℝ) (h : radius p ≤ 1 - |z|) :
    alt (locate p z h) = z := by
  rw [locate, alt_wedge]

/-- At height z the available planar radius is w = 1 - |z|.
Multiply each planar position by w in the core and interpolate
to the identity at the boundary. -/
def gain (w r : ℝ) := max w (1 - 2*(w-r))

theorem gain_edge {w : ℝ} (h : w ≤ 1) : gain w w = 1 := by
  simp [gain, h]

theorem gain_pos {w r : ℝ} (h : 0 ≤ r) : 0 < gain w r := by
  unfold gain
  rcases le_or_gt w 0 with k | k
  · exact lt_of_lt_of_le (by linarith) (le_max_right ..)
  · exact lt_of_lt_of_le k (le_max_left ..)

theorem gain_mono (w : ℝ) {r s : ℝ} (h : r ≤ s) : gain w r ≤ gain w s :=
  max_le_max le_rfl (by linarith)

theorem radial_inj {w r s : ℝ} (a : 0 ≤ r) (b : 0 ≤ s)
    (e : gain w r * r = gain w s * s) : r = s := by
  have f {t u : ℝ} (i : 0 ≤ t) (j : t < u) : gain w t * t < gain w u * u :=
    (mul_lt_mul_of_pos_left j (gain_pos i)).trans_le
      (mul_le_mul_of_nonneg_right (gain_mono w j.le) (i.trans j.le))
  exact le_antisymm (le_of_not_gt (fun h => (f b h).ne e.symm))
    (le_of_not_gt (fun h => (f a h).ne e))

def factor (x : Ball) := gain (1 - |alt x|) (radius (xy x))

theorem factor_pos (x : Ball) : 0 < factor x := gain_pos (radius_nonneg _)

theorem fits (x : Ball) : radius (mult (factor x) (xy x)) ≤ 1 - |alt x| := by
  rw [radius_mult (factor_pos x).le]
  have h : factor x ≤ 1 := (gain_mono _ (radius_at x)).trans_eq
    (gain_edge (by linarith [abs_nonneg (alt x)]))
  exact (mul_le_of_le_one_left (radius_nonneg _) h).trans (radius_at x)

def focus (x : Ball) : Ball := locate _ _ (fits x)

theorem focus_xy (x : Ball) : xy (focus x) = mult (factor x) (xy x) := locate_xy ..

theorem focus_alt (x : Ball) : alt (focus x) = alt x := locate_alt ..

theorem focus_continuous : Continuous focus := by
  have a : Continuous factor := by
    have := xy_continuous
    have := alt_continuous
    have := radius_cont
    unfold factor gain
    fun_prop
  have := xy_continuous
  have := alt_continuous
  apply wedge.continuous.comp
  apply Continuous.subtype_mk
  unfold mult
  fun_prop

theorem focus_injective : Function.Injective focus := by
  intro x y h
  have a := congrArg alt h
  have b := congrArg xy h
  rw [focus_alt, focus_alt] at a
  rw [focus_xy, focus_xy] at b
  have e := congrArg radius b
  rw [radius_mult (factor_pos x).le, radius_mult (factor_pos y).le] at e
  unfold factor at e
  rw [a] at e
  have r := radial_inj (radius_nonneg _) (radius_nonneg _) e
  have k : factor x = factor y := by rw [factor, factor, r, a]
  rw [k] at b
  have l := (factor_pos y).ne'
  exact determine (Prod.ext (mul_left_cancel₀ l (Prod.mk.inj b).1)
    (mul_left_cancel₀ l (Prod.mk.inj b).2)) a

theorem focus_onto : Function.Surjective focus := by
  intro x
  let w := 1 - |alt x|
  have h : w ≤ 1 := sub_le_self _ (abs_nonneg _)
  have c : Continuous (fun t => gain w t * t) := by unfold gain; fun_prop
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc
    ((radius_nonneg (xy x)).trans (radius_at x)) c.continuousOn
    (show radius (xy x) ∈ Set.Icc (gain w 0 * 0) (gain w w * w) by
      rw [mul_zero, gain_edge h, one_mul]
      exact ⟨radius_nonneg _, radius_at _⟩)
  change gain w t * t = radius (xy x) at eq
  have b := gain_pos (w := w) ht.1
  let p := mult (gain w t)⁻¹ (xy x)
  have r : radius p = t := by
    rw [show p = _ from rfl, radius_mult (inv_pos.mpr b).le, ← eq, inv_mul_cancel_left₀ b.ne']
  let y := locate p (alt x) (r.le.trans ht.2)
  have a : alt y = alt x := locate_alt ..
  have d : xy y = p := locate_xy ..
  have f : factor y = gain w t := by rw [factor, a, d, r]
  refine ⟨y, determine ?_ (by rw [focus_alt, a])⟩
  rw [focus_xy, d, f]
  simp only [p, mult, mul_inv_cancel_left₀ b.ne']

def frame : Ball ≃ₜ Ball :=
  (Equiv.ofBijective _ ⟨focus_injective, focus_onto⟩).toHomeomorphOfContinuousClosed
    focus_continuous focus_continuous.isClosedMap

theorem frame_fixed : Fixed frame := by
  intro p
  have e := (rim (pt 1 p)).mpr ⟨p, rfl⟩
  have h : factor (pt 1 p) = 1 := by
    rw [factor, radius_eq, e, gain_edge (sub_le_self _ (abs_nonneg _))]
  exact determine (by rw [show frame _ = focus (pt 1 p) from rfl, focus_xy, h]; simp [mult])
    (focus_alt _)

theorem frame_core {x : Ball} (h : Thin x) :
    xy (frame x) = mult (1 - |alt x|) (xy x) ∧ alt (frame x) = alt x := by
  refine ⟨(focus_xy x).trans ?_, focus_alt x⟩
  have e : factor x = 1 - |alt x| := by
    unfold Thin at h
    rw [factor, radius_eq, gain, max_eq_left (by linarith)]
  rw [e]

theorem thin_alt {x : Ball} (h : Thin x) : |alt x| < 1 := by
  unfold Thin gap at h
  linarith [abs_nonneg (xy x).1, abs_nonneg (xy x).2]

end Jones.Arborescent.Pillow.Geometry.Screen
