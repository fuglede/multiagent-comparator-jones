import ArborescentTopology.Book
import ArborescentTopology.CompactMotion

/-!
# Changing the sizes of three consecutive ball sectors
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

def resize (s : I) : I :=
  ⟨min (2 * (s : ℝ)) (min (s + 1 / 4) ((1 + s) / 2)), by
    constructor
    · exact le_min (by linarith [s.prop.1]) (le_min (by linarith [s.prop.1])
        (by linarith [s.prop.1]))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith [s.prop.2]))⟩

theorem resize_strict : StrictMono resize := by
  intro s t h
  change (s : ℝ) < t at h
  change (resize s : ℝ) < resize t
  simp only [resize, min_def]
  grind

theorem resize_first (s : I) : resize (scale false (scale false s)) = scale false s := by
  have a : ((0 : I) : ℝ) = 0 := rfl
  apply Subtype.ext
  have := s.prop.2
  simp only [resize, scale, bit, Bool.false_eq_true, ite_false, a, min_def]
  grind

theorem resize_middle (s : I) :
    resize (scale false (scale true s)) = scale true (scale false s) := by
  have a : ((0 : I) : ℝ) = 0 := rfl
  have b : ((1 : I) : ℝ) = 1 := rfl
  apply Subtype.ext
  have := s.prop.1
  have := s.prop.2
  simp only [resize, scale, bit, Bool.false_eq_true, ite_false, ite_true, a, b, min_def]
  grind

theorem resize_last (s : I) : resize (scale true s) = scale true (scale true s) := by
  have b : ((1 : I) : ℝ) = 1 := rfl
  apply Subtype.ext
  have := s.prop.1
  simp only [resize, scale, bit, ite_true, b, min_def]
  grind

def warp (t s : I) : I :=
  ⟨(1 - (t : ℝ)) * s + t * resize s, by
    have a := sub_nonneg.mpr t.prop.2
    exact ⟨add_nonneg (mul_nonneg a s.prop.1) (mul_nonneg t.prop.1 (resize s).prop.1),
      by linarith [mul_le_of_le_one_right a s.prop.2,
        mul_le_of_le_one_right t.prop.1 (resize s).prop.2]⟩⟩

theorem warp_continuous : Continuous (fun z : I × I => warp z.1 z.2) := by
  apply Continuous.subtype_mk
  unfold resize
  fun_prop

theorem warp_strict (t : I) : StrictMono (warp t) := by
  intro s u h
  have k : (resize s : ℝ) < resize u := resize_strict h
  change (s : ℝ) < u at h
  change (warp t s : ℝ) < warp t u
  simp only [warp]
  rcases t.prop.1.eq_or_lt with z | z
  · rw [← z]
    simpa
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr t.prop.2))
    (mul_lt_mul_of_pos_left k z)

theorem warp_start (s : I) : warp 0 s = s := Subtype.ext (by simp [warp])
theorem warp_end (s : I) : warp 1 s = resize s := Subtype.ext (by simp [warp])

theorem warp_zero (t : I) : warp t 0 = 0 := Subtype.ext (by norm_num [warp, resize])
theorem warp_one (t : I) : warp t 1 = 1 := Subtype.ext (by norm_num [warp, resize, min_def])

theorem warp_bijective (t : I) : Function.Bijective (warp t) :=
  ⟨(warp_strict t).injective, interval_surjective (warp t)
    (warp_continuous.comp ((continuous_const (y := t)).prodMk continuous_id))
    (warp_zero t) (warp_one t)⟩

theorem warp_cycle (t s u : I) : cyclic (warp t s) (warp t u) ↔ cyclic s u := by
  have h := (warp_bijective t).injective
  have z (x : I) : warp t x = 0 ↔ x = 0 := by
    conv_lhs => rhs; rw [← warp_zero t]
    exact h.eq_iff
  have o (x : I) : warp t x = 1 ↔ x = 1 := by
    conv_lhs => rhs; rw [← warp_one t]
    exact h.eq_iff
  simp only [cyclic, z, o, h.eq_iff]

end Jones.Arborescent.Pillow.Geometry.SumBall
