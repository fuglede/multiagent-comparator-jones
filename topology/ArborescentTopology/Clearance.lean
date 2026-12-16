import ArborescentTopology.Fibrewise

/-!
# Clearing space for the seam while preserving the heights of crossings in order
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

attribute [local irreducible] Ball.pt wedge slice embed SumBall.chart

def compress : Change where
  f p z := max (3*z - 2*spanX p) (min (z/3) (3*z + 2*spanX p))
  cont := by unfold spanX norm; fun_prop
  mono p := by
    intro x y h
    simp only [max_def, min_def]
    grind
  ends p t e := by
    rw [← e]
    rcases le_total 0 t with h | h
    · simp only [abs_of_nonneg h, max_def, min_def]
      grind
    · simp only [abs_of_nonpos h, max_def, min_def]
      grind

theorem compress_core {p : Plane} {z : ℝ} (h : 3*|z| ≤ 2*spanX p) :
    compress.f p z = z/3 := by
  have a := neg_le_abs z
  have b := le_abs_self z
  simp only [compress, max_def, min_def]
  grind

def nudge (i : Bool) : Change where
  f p x := x + sign i * min |p.2| ((spanX p - |x|)/2)
  cont := by unfold spanX norm; fun_prop
  mono p := by
    intro x y h
    have u : |x| ≤ |y| + (y - x) := by
      exact abs_le.mpr ⟨by linarith [neg_le_abs y], by linarith [le_abs_self y]⟩
    have v : |y| ≤ |x| + (y - x) := by
      exact abs_le.mpr ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
    cases i <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true, min_def] <;> grind
  ends p t e := by simp [← e]

def adjust (i : Bool) : Wedge ≃ₜ Wedge :=
  depth.trans (compress.homeo.trans (depth.trans (nudge i).homeo))

theorem adjust_fixed (i : Bool) {p : Wedge} (h : Rim p) : adjust i p = p := by
  simp only [adjust, Homeomorph.trans_apply, compress.fixed (exchange_rim h)]
  exact (nudge i).fixed h

theorem adjust_core (i : Bool) (p : Wedge) (h : Thin (wedge p)) :
    (adjust i p).val =
      (p.val.1 + sign i * |p.val.2.2/3|, p.val.2.1, p.val.2.2/3) := by
  rw [Thin, xy_wedge, alt_wedge] at h
  simp only [gap, abs_neg, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h
  have a : 3 * |p.val.2.2| ≤ 2 * spanX (p.val.2.1, p.val.1) := by
    simp only [spanX, norm]
    linarith
  have b : |p.val.2.2/3| ≤ (spanX (p.val.2.1, p.val.2.2/3) - |p.val.1|)/2 := by
    simp only [spanX, norm, abs_div, abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    linarith [abs_nonneg p.val.2.2]
  change ((nudge i).homeo (exchange (compress.homeo (exchange p)))).val = _
  simp only [Change.value, exchange, compress_core a]
  change (p.val.1 + sign i * min _ _, _, _) = _
  rw [min_eq_left b]

def inner (i : Bool) : Ball ≃ₜ Ball :=
  wedge.symm.trans ((adjust i).trans SumBall.chart)

theorem inner_fixed (i : Bool) : Fixed (inner i) := by
  intro p
  obtain ⟨j, d, rfl⟩ := disk_onto p
  change SumBall.chart (adjust i (wedge.symm _)) = _
  rw [← wedge_point, Homeomorph.symm_apply_apply, adjust_fixed i (on_edge j d),
    chart_end, wedge_point]

def put (i : Bool) (x : Ball) := switch (embed i (inner i x))

theorem put_continuous (i : Bool) : Continuous (put i) :=
  switch.continuous.comp ((embed_embedding i).continuous.comp (inner i).continuous)

theorem put_injective (i : Bool) : Function.Injective (put i) :=
  switch.injective.comp ((embed_embedding i).injective.comp (inner i).injective)

theorem put_relative (A B : Set Ball) :
    Relative (join A B) (put false '' A ∪ put true '' B) := by
  refine (join_relative (Relative.of_fixed _ (inner_fixed false) rfl)
    (Relative.of_fixed _ (inner_fixed true) rfl)).trans ?_
  apply Relative.of_fixed _ switch_fixed
  rw [join, Set.image_union, Set.image_image, Set.image_image, Set.image_image, Set.image_image]
  rfl

end Jones.Arborescent.Pillow.Geometry.Screen
