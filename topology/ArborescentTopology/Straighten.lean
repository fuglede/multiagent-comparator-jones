import ArborescentTopology.Standard

/-!
# Straightening the standard closure to a great circle

First spread the four radial segments in the horizontal coordinates.
The result is a graph in the fourth coordinate. Subtract that graph
and normalize along rays. All maps and inverses vary continuously
from the identity.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open unitInterval

private def clip (b x : ℝ) := max (-(max 0 b)) (min (max 0 b) x)
private def spread (b x : ℝ) := x + clip b x
private def shrink (b x : ℝ) := x - clip b (x / 2)

private theorem shrink_spread (b x : ℝ) : shrink b (spread b x) = x := by
  simp only [shrink, spread, clip, max_def, min_def]
  grind

private theorem spread_shrink (b x : ℝ) : spread b (shrink b x) = x := by
  simp only [shrink, spread, clip, max_def, min_def]
  grind

private theorem abs_spread (b x : ℝ) :
    |spread b x| = |x| + min |x| (max 0 b) := by
  simp only [spread, clip, abs_eq_max_neg, max_def, min_def]
  grind

private theorem spread_mul (b x : ℝ) {t : ℝ} (h : 0 ≤ t) :
    spread (t * b) (t * x) = t * spread b x := by
  simp only [spread, clip, mul_add, mul_max_of_nonneg _ _ h, mul_min_of_nonneg _ _ h,
    mul_neg, mul_zero]

private def graph (u v : ℝ) := max (-(u/2)) (min (v/2) (v-u))

private theorem graph_mul (u v : ℝ) {t : ℝ} (h : 0 ≤ t) :
    graph (t * u) (t * v) = t * graph u v := by
  simp only [graph, mul_max_of_nonneg _ _ h, mul_min_of_nonneg _ _ h,
    mul_neg, mul_div_assoc, mul_sub]

private theorem graph_iff {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    t = graph (u + min u (max 0 (-t))) (v + min v (max 0 t)) ↔ Profile u v t := by
  simp only [graph, Profile, abs_le, max_def, min_def]
  grind

private def widen (s : ℝ) (x : Four) : Four :=
  (((spread (s * -x.2) x.1.1.1, spread (s * x.2) x.1.1.2), x.1.2), x.2)

private def narrow (s : ℝ) (x : Four) : Four :=
  (((shrink (s * -x.2) x.1.1.1, shrink (s * x.2) x.1.1.2), x.1.2), x.2)

private def shift (s : ℝ) (x : Four) : Four :=
  (x.1, x.2 - s * graph |x.1.1.1| |x.1.1.2|)

private def openUp : Isotopy Four where
  atTime s := {
    toFun := widen s
    invFun := narrow s
    left_inv x := by simp [narrow, widen, shrink_spread]
    right_inv x := by simp [narrow, widen, spread_shrink]
    continuous_toFun := by unfold widen spread clip; fun_prop
    continuous_invFun := by unfold narrow shrink clip; fun_prop }
  forward := by
    change Continuous (fun z : I × Four => widen z.1 z.2)
    unfold widen spread clip
    fun_prop
  backward := by
    change Continuous (fun z : I × Four => narrow z.1 z.2)
    unfold narrow shrink clip
    fun_prop

private def flatten : Isotopy Four where
  atTime s := {
    toFun := shift s
    invFun := shift (-(s : ℝ))
    left_inv x := by simp [shift]
    right_inv x := by simp [shift]
    continuous_toFun := by unfold shift graph; fun_prop
    continuous_invFun := by unfold shift graph; fun_prop }
  forward := by
    change Continuous (fun z : I × Four => shift z.1 z.2)
    unfold shift graph
    fun_prop
  backward := by
    change Continuous (fun z : I × Four => shift (-(z.1 : ℝ)) z.2)
    unfold shift graph
    fun_prop

private def deformation := flatten.compose openUp

private theorem homogeneous (s : I) : Homogeneous (deformation.atTime s) := by
  intro t ht x
  have a : widen s (dilate t x) = dilate t (widen s x) := by
    simp only [widen, dilate, Ball.times, ← mul_neg,
      mul_left_comm (s : ℝ) t, spread_mul _ _ ht]
  change shift s (widen s (dilate t x)) = dilate t (shift s (widen s x))
  rw [a]
  simp only [shift, dilate, Ball.times, abs_mul, abs_of_nonneg ht, graph_mul _ _ ht, mul_sub,
    mul_left_comm (s : ℝ) t]

def straighten : Isotopy Model := poly.lift deformation homogeneous

theorem straighten_start (x : Model) : straighten.atTime 0 x = x := by
  apply Subtype.ext
  have a : deformation.atTime 0 x.val = x.val := by
    change shift 0 (widen 0 x.val) = _
    simp [shift, widen, spread, clip]
  change dilate (poly.length (deformation.atTime 0 x.val))⁻¹ (deformation.atTime 0 x.val) = x.val
  rw [a, x.prop, inv_one, dilate_one]

theorem straighten_end (x : Model) :
    straighten.atTime 1 x ∈ Equator ↔ x ∈ reference := by
  let y := deformation.atTime 1 x.val
  have nz : y ≠ 0 := fun e => Measure.nonzero x
    ((deformation.atTime 1).injective (e.trans (homogeneous 1).zero.symm))
  have a := (inv_pos.mpr (poly.positive y nz)).ne'
  change ((poly.length y)⁻¹ * y.1.2 = 0 ∧ (poly.length y)⁻¹ * y.2 = 0) ↔ _
  rw [← standard_iff]
  simp only [mul_eq_zero, a, false_or]
  change (x.val.1.2 = 0 ∧ (shift 1 (widen 1 x.val)).2 = 0) ↔ Standard _
  simp only [shift, widen, one_mul, sub_eq_zero, abs_spread, Standard]
  rw [graph_iff (abs_nonneg _) (abs_nonneg _)]

theorem standard_ambient : Ambient reference (Equator (m := poly)) := by
  refine ⟨straighten, straighten_start, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := (straighten.atTime 1).surjective y
  rw [straighten_end]
  exact ⟨by rintro ⟨z, h, e⟩; exact (straighten.atTime 1).injective e ▸ h,
    fun h => ⟨_, h, rfl⟩⟩

theorem round_reference : Ambient (round '' reference) (Equator (m := euclidean)) := by
  have h := standard_ambient.transport round
  have e : round '' (Equator (m := poly)) = Equator (m := euclidean) := by
    ext y
    obtain ⟨x, rfl⟩ := round.surjective y
    rw [round_equator]
    exact ⟨by rintro ⟨z, k, f⟩; exact round.injective f ▸ k, fun k => ⟨_, k, rfl⟩⟩
  rwa [e] at h

end Jones.Arborescent.Pillow.Geometry.Three
