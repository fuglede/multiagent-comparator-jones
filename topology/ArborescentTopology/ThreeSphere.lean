import ArborescentTopology.Ball

/-!
# The round and polyhedral three-spheres

Both spheres are sections of the positive rays of real four-space.
The polyhedral one is the suspension of the square bipyramid. The
radial construction also restricts homogeneous homeomorphisms to either
sphere, with joint continuity for families.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Topology unitInterval

abbrev Four := Space × ℝ

def dilate (t : ℝ) (x : Four) : Four := (Ball.times t x.1, t * x.2)

theorem dilate_one (x : Four) : dilate 1 x = x := by simp [dilate, Ball.times]

theorem dilate_zero (x : Four) : dilate 0 x = 0 := by simp [dilate, Ball.times]

theorem dilate_mul (s t : ℝ) (x : Four) :
    dilate s (dilate t x) = dilate (s * t) x := by simp [dilate, Ball.times, mul_assoc]

theorem continuous_dilate {X : Type} [TopologicalSpace X] {t : X → ℝ} {x : X → Four}
    (ht : Continuous t) (hx : Continuous x) : Continuous (fun z => dilate (t z) (x z)) := by
  unfold dilate Ball.times
  fun_prop

def Homogeneous (f : Four → Four) := ∀ t : ℝ, 0 ≤ t → ∀ x, f (dilate t x) = dilate t (f x)

theorem Homogeneous.zero {f : Four → Four} (h : Homogeneous f) : f 0 = 0 := by
  simpa only [dilate_zero] using h 0 le_rfl 0

theorem Homogeneous.inverse {f : Four ≃ₜ Four} (h : Homogeneous f) : Homogeneous f.symm := by
  intro t ht x
  apply f.injective
  rw [h t ht, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

structure Measure where
  length : Four → ℝ
  continuous : Continuous length
  zero : length 0 = 0
  positive : ∀ x, x ≠ 0 → 0 < length x
  mul : ∀ t, 0 ≤ t → ∀ x, length (dilate t x) = t * length x

namespace Measure

abbrev Level (m : Measure) := {x : Four // m.length x = 1}

theorem nonzero {m : Measure} (x : m.Level) : x.val ≠ 0 := by
  intro h
  have a := x.prop
  rw [h, m.zero] at a
  exact zero_ne_one a

variable {m : Measure} (n : Measure)

def normalize (x : Four) (h : x ≠ 0) : n.Level :=
  ⟨dilate (n.length x)⁻¹ x, by
    have e := n.positive x h
    rw [n.mul _ (inv_pos.mpr e).le, inv_mul_cancel₀ e.ne']⟩

theorem continuous_normalize {X : Type} [TopologicalSpace X] {f : X → Four}
    (c : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous (fun x => n.normalize (f x) (h x)) := by
  apply Continuous.subtype_mk
  exact continuous_dilate ((n.continuous.comp c).inv₀ (fun x => (n.positive _ (h x)).ne')) c

private theorem nonzero_map {f : Four ≃ₜ Four} (h : Homogeneous f) (x : m.Level) :
    f x.val ≠ 0 := fun e => nonzero x (f.injective (e.trans h.zero.symm))

def rescale (f : Four ≃ₜ Four) (h : Homogeneous f) (x : m.Level) : n.Level :=
  n.normalize (f x.val) (nonzero_map h x)

theorem unscale (f : Four ≃ₜ Four) (h : Homogeneous f) (x : m.Level) :
    rescale m f.symm h.inverse (rescale n f h x) = x := by
  apply Subtype.ext
  have a := n.positive _ (nonzero_map h x)
  have b := (inv_pos.mpr a).le
  simp only [rescale, normalize, h.inverse _ b, Homeomorph.symm_apply_apply,
    m.mul _ b, x.prop, mul_one, inv_inv, dilate_mul, mul_inv_cancel₀ a.ne', dilate_one]

def transport (m n : Measure) (f : Four ≃ₜ Four) (h : Homogeneous f) : m.Level ≃ₜ n.Level where
  toFun := rescale n f h
  invFun := rescale m f.symm h.inverse
  left_inv := unscale n f h
  right_inv := unscale m f.symm h.inverse
  continuous_toFun := n.continuous_normalize (f.continuous.comp continuous_subtype_val)
    (nonzero_map h)
  continuous_invFun := m.continuous_normalize (f.symm.continuous.comp continuous_subtype_val)
    (nonzero_map h.inverse)

def lift (m : Measure) (H : Isotopy Four) (h : ∀ t, Homogeneous (H.atTime t)) :
    Isotopy m.Level where
  atTime t := m.transport m (H.atTime t) (h t)
  forward := m.continuous_normalize
    (H.forward.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun z => nonzero_map (h z.1) z.2)
  backward := m.continuous_normalize
    (H.backward.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun z => nonzero_map (h z.1).inverse z.2)

end Measure

theorem gauge_times (t : ℝ) (a : 0 ≤ t) (p : Space) :
    gauge (Ball.times t p) = t * gauge p := by
  simp only [gauge, Ball.times, abs_mul, abs_of_nonneg a, mul_max_of_nonneg _ _ a, mul_add]

theorem gauge_nonneg (p : Space) : 0 ≤ gauge p :=
  add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (abs_nonneg _)

theorem gauge_zero {p : Space} (h : gauge p = 0) : p = 0 := by
  unfold gauge at h
  have a := le_max_left |p.1.1| |p.1.2|
  have b := le_max_right |p.1.1| |p.1.2|
  apply Prod.ext
  · apply Prod.ext
    · exact abs_eq_zero.mp (by linarith [abs_nonneg p.1.1, abs_nonneg p.2])
    · exact abs_eq_zero.mp (by linarith [abs_nonneg p.1.2, abs_nonneg p.2])
  · exact abs_eq_zero.mp (by linarith [abs_nonneg p.1.1, abs_nonneg p.2])

def poly : Measure where
  length x := gauge x.1 + |x.2|
  continuous := by unfold gauge; fun_prop
  zero := by simp [gauge]
  positive x h := by
    by_contra! a
    apply h
    exact Prod.ext (gauge_zero (by linarith [gauge_nonneg x.1, abs_nonneg x.2]))
      (abs_eq_zero.mp (by linarith [gauge_nonneg x.1, abs_nonneg x.2]))
  mul t ht x := by simp [dilate, gauge_times t ht, abs_mul, abs_of_nonneg ht, mul_add]

def euclidean : Measure where
  length x := Real.sqrt (squares x.1 + x.2 ^ 2)
  continuous := by unfold squares; fun_prop
  zero := by simp [squares]
  positive x h := by
    apply Real.sqrt_pos.mpr
    by_contra! a
    apply h
    unfold squares at a
    have a₁ := sq_nonneg x.1.1.1
    have a₂ := sq_nonneg x.1.1.2
    have a₃ := sq_nonneg x.1.2
    have a₄ := sq_nonneg x.2
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
    all_goals exact sq_eq_zero_iff.mp (by linarith)
  mul t ht x := by
    simp only [dilate, Ball.squares_times, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht]

abbrev Model := poly.Level
abbrev RoundThree := euclidean.Level

theorem round_iff (x : Four) : euclidean.length x = 1 ↔ squares x.1 + x.2 ^ 2 = 1 :=
  Real.sqrt_eq_one

def round : Model ≃ₜ RoundThree :=
  poly.transport euclidean (.refl _) (by intro t _ x; rfl)

def Equator {m : Measure} : Set m.Level := {x | x.val.1.2 = 0 ∧ x.val.2 = 0}

theorem round_equator (x : Model) : round x ∈ Equator ↔ x ∈ Equator := by
  have a := (inv_pos.mpr (euclidean.positive x.val (Measure.nonzero x))).ne'
  change ((euclidean.length x.val)⁻¹ * x.val.1.2 = 0 ∧
    (euclidean.length x.val)⁻¹ * x.val.2 = 0) ↔ _
  simp [a, Equator, mul_eq_zero]

end Jones.Arborescent.Pillow.Geometry.Three
