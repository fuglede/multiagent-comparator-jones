import ArborescentTopology.Polar
import ArborescentTopology.Drawing

/-!
# The one-parameter twist in the disk

Angular units are half turns. Motion is rigid on the core, decreases
linearly on the annulus and vanishes on the perimeter. The time-one
map is identified with the terminal generator in the drawing calculus.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Patch

open Topology unitInterval

def amount (r : I) := min 1 (2 * (1 - (r : ℝ)))

theorem amount_continuous : Continuous amount := by unfold amount; fun_prop

theorem amount_column (r : I) : Strip.rho (column r) = amount r := by
  simp only [Strip.rho, column, amount, min_def]
  have := r.prop.2
  grind

theorem amount_core {r : I} (h : r ≤ half) : amount r = 1 := by
  change (r : ℝ) ≤ 1 / 2 at h
  exact min_eq_left (by linarith)

theorem polar_shear (r : I) (a : Angle) :
    shear (chart (polar r a)).val =
      (chart (polar r (a + phase (amount r)))).val := by
  rcases le_total r half with h | h
  · rw [amount_core h, polar_opposite, core _ ((size_inner _).mp ((polar_small _ _).mpr h))]
  · rw [polar_outer h, polar_outer h, ring_shear, amount_column]

def coordinates (p : Diamond) : I × Angle :=
  Function.surjInv polar_onto p

def rotate (s : ℝ) (p : Diamond) : Diamond :=
  polar (coordinates p).1 ((coordinates p).2 + phase (s * amount (coordinates p).1))

theorem rotate_polar (s : ℝ) (r : I) (a : Angle) :
    rotate s (polar r a) = polar r (a + phase (s * amount r)) := by
  obtain ⟨e, h⟩ := polar_eq.mp (show polar (coordinates (polar r a)).1
    (coordinates (polar r a)).2 = polar r a from Function.rightInverse_surjInv polar_onto _)
  rw [rotate, e, polar_eq]
  exact ⟨rfl, h.imp (fun k => e ▸ k) (fun k => by rw [k])⟩

theorem rotate_continuous {f : I → ℝ} (h : Continuous f) :
    Continuous (fun z : I × Diamond => rotate (f z.1) z.2) := by
  apply polar_quotient.continuous_lift_prod_right
  simp only [rotate_polar]
  exact polar_continuous.comp (continuous_snd.fst.prodMk
    (continuous_snd.snd.add (phase_quotient.continuous.comp
      ((h.comp continuous_fst).mul (amount_continuous.comp continuous_snd.fst)))))

theorem rotate_zero (p : Diamond) : rotate 0 p = p := by
  obtain ⟨⟨r, a⟩, rfl⟩ := polar_onto p
  change rotate 0 (polar r a) = polar r a
  rw [rotate_polar, zero_mul, show phase 0 = 0 from rfl, add_zero]

theorem rotate_add (s t : ℝ) (p : Diamond) :
    rotate s (rotate t p) = rotate (s + t) p := by
  obtain ⟨⟨r, a⟩, rfl⟩ := polar_onto p
  change rotate s (rotate t (polar r a)) = rotate (s + t) (polar r a)
  rw [rotate_polar, rotate_polar, rotate_polar, add_mul, add_assoc,
    add_comm (phase (t * amount r))]
  rfl

theorem rotate_fixed (s : ℝ) (a : Angle) : rotate s (polar 1 a) = polar 1 a := by
  rw [rotate_polar, show amount 1 = 0 by norm_num [amount], mul_zero,
    show phase 0 = 0 from rfl, add_zero]

theorem rotate_one (p : Diamond) : (chart (rotate 1 p)).val = shear (chart p).val := by
  obtain ⟨⟨r, a⟩, rfl⟩ := polar_onto p
  change (chart (rotate 1 (polar r a))).val = shear (chart (polar r a)).val
  rw [rotate_polar, one_mul, polar_shear]

attribute [local irreducible] rotate

theorem rotate_slice (s : ℝ) : Continuous (rotate s) :=
  (rotate_continuous (f := fun _ => s) continuous_const).comp
    (show Continuous (fun p : Diamond => ((0 : I), p)) by fun_prop)

def rotation : Isotopy Diamond where
  atTime t := {
    toFun := rotate t
    invFun := rotate (-(t : ℝ))
    left_inv := fun p => by rw [rotate_add, neg_add_cancel, rotate_zero]
    right_inv := fun p => by rw [rotate_add, add_neg_cancel, rotate_zero]
    continuous_toFun := rotate_slice t
    continuous_invFun := rotate_slice (-(t : ℝ)) }
  forward := rotate_continuous (f := fun t => t) continuous_subtype_val
  backward := rotate_continuous (f := fun t => -(t : ℝ)) continuous_subtype_val.neg

end Jones.Arborescent.Pillow.Geometry.Patch
