import ArborescentTopology.Regular

/-!
# Height and projected incidence on a crossing tile
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Patch (track half)

attribute [local irreducible] Ball.pt wedge slice track

def thread (i b : Bool) (t : I) := switch (slice t (track i b t))

def distAt (t : I) := |1 - 2*(t:ℝ)|

theorem distAt_le (t : I) : distAt t ≤ 1 :=
  abs_le.mpr ⟨by linarith [t.prop.2], by linarith [t.prop.1]⟩

def cut (t : I) := Disk.clip (distAt t - 1/2)

theorem cut_bounds (t : I) : 0 ≤ cut t ∧ cut t ≤ 1/2 ∧ distAt t ≤ 1/2 + cut t := by
  have := distAt_le t
  unfold cut Disk.clip
  grind

theorem dimensions (i b : Bool) (t : I) :
    |(track i b t).val.1| = 2/3*(distAt t + cut t) ∧
    |(track i b t).val.2| = 2/3*(1/2 - cut t) := by
  suffices h : |(track i false t).val.1| = 2/3*(distAt t + cut t) ∧
      |(track i false t).val.2| = 2/3*(1/2 - cut t) by
    cases b
    · exact h
    · rw [Patch.track_other]
      simpa only [Patch.turn, Pillow.neg, abs_neg] using h
  have h := (cut_bounds t).1
  have k := sub_nonneg.mpr (cut_bounds t).2.1
  have a : 0 ≤ distAt t := abs_nonneg _
  rw [Patch.first_formula]
  change |2/3 * (if _ then distAt t + cut t else -(distAt t + cut t))| = _ ∧
    |2/3 * Disk.side i ((1:ℝ)/2 - cut t)| = _
  cases i <;> simp only [Disk.side, abs_mul, ite_true, Bool.false_eq_true, ite_false, abs_neg,
    abs_of_nonneg k, abs_of_pos (show (0:ℝ) < 2/3 by norm_num)]
  all_goals split <;> simp only [abs_neg, abs_of_nonneg (add_nonneg a h), and_self]

theorem norm_track (i b : Bool) (t : I) :
    norm (track i b t).val = (distAt t + 1 - cut t)/3 := by
  rw [norm, (dimensions ..).1, (dimensions ..).2]
  ring

theorem low (i b : Bool) (t : I) : norm (track i b t).val ≤ 1/2 := by
  rw [norm_track]
  linarith [(cut_bounds t).2.2]

theorem thread_xy (i b : Bool) (t : I) :
    xy (thread i b t) =
      ((2*(t:ℝ)-1) * (1 - norm (track i b t).val), -(track i b t).val.1 / 2) := by
  rw [thread, switch_slice, xy_wedge]
  rfl

theorem thread_thin (i b : Bool) (t : I) : Thin (thread i b t) := by
  rw [Thin, thread_xy, thread, switch_slice, alt_wedge]
  simp only [SumBall.coord, gap, abs_mul, abs_div, abs_neg,
    abs_of_nonneg (show 0 ≤ 1 - norm (track i b t).val by linarith [low i b t]),
    abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_sub_comm (2*(t:ℝ)) 1,
    (dimensions i b t).1, (dimensions i b t).2]
  have e := mul_nonneg (sub_nonneg.mpr (distAt_le t)) (sub_nonneg.mpr (low i b t))
  rw [norm_track] at e ⊢
  change _ ≤ 2 * (1 - distAt t * _ - _)
  linarith [(cut_bounds t).2.2, distAt_le t]

theorem thread_time {i b c : Bool} {s t : I}
    (h : xy (thread i b s) = xy (thread i c t)) : s = t := by
  rw [thread_xy, thread_xy] at h
  obtain ⟨x, y⟩ := Prod.mk.inj h
  have h := congrArg abs y
  simp only [abs_div, abs_neg, (dimensions ..).1,
    abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h
  have a : distAt s = distAt t := by
    unfold cut Disk.clip at h
    grind
  have e : cut s = cut t := by rw [cut, cut, a]
  have r : norm (track i b s).val = norm (track i c t).val := by
    rw [norm_track, norm_track, a, e]
  rw [r] at x
  have g := mul_right_cancel₀ (show 1 - norm (track i c t).val ≠ 0 by linarith [low i c t]) x
  exact Subtype.ext (by linarith)

theorem thread_equal (i : Bool) (s t : I) :
    xy (thread i false s) = xy (thread i true t) ↔ s = half ∧ t = half := by
  constructor
  · intro h
    obtain rfl := thread_time h
    rw [thread_xy, thread_xy] at h
    apply (Patch.crossing_unique i s s).mp
    exact Prod.ext (by
      change (track i false s).val.1 = (track i true s).val.1
      linarith [(Prod.mk.inj h).2]) rfl
  · rintro ⟨rfl, rfl⟩
    have e := (Patch.crossing_unique i half half).mpr ⟨rfl, rfl⟩
    have p : (track i false half).val.1 = (track i true half).val.1 := (Prod.mk.inj e).1
    rw [thread_xy, thread_xy, norm_track, norm_track, p]

end Jones.Arborescent.Pillow.Geometry.Screen
