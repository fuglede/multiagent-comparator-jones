import ArborescentTopology.Clearance

/-!
# The two projected subballs occupy opposite half disks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

attribute [local irreducible] Ball.pt wedge embed SumBall.chart

def halfMap (i : Bool) : Plane ≃ₜ Plane where
  toFun p := ((p.1 + sign i * (1 - |p.2|)) / 2, p.2)
  invFun p := (2*p.1 - sign i * (1 - |p.2|), p.2)
  left_inv p := Prod.ext (by dsimp only; ring) rfl
  right_inv p := Prod.ext (by dsimp only; ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem embed_coordinates (i : Bool) (p : Wedge) :
    (wedge.symm (switch (embed i (SumBall.chart p)))).val =
      ((p.val.1 + sign i * (1 - norm p.val.2))/2, p.val.2) := by
  obtain ⟨⟨s, d⟩, h⟩ := slice_onto (SumBall.chart p)
  change SumBall.chart (SumBall.coord s d) = _ at h
  obtain rfl := SumBall.chart.injective h
  rw [← slice, embed_slice, switch_slice, Homeomorph.symm_apply_apply]
  refine Prod.ext ?_ rfl
  cases i <;> simp [SumBall.coord, SumBall.scale, bit, sign] <;> ring

theorem put_view (i : Bool) {x : Ball} (h : Thin x) :
    xy (put i x) = halfMap i (xy x) ∧ alt (put i x) = alt x / 3 := by
  obtain ⟨p, rfl⟩ := wedge.surjective x
  have e : put i (wedge p) = switch (embed i (SumBall.chart (adjust i p))) := by
    rw [put, inner, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  rw [e, xy_wedge, alt_wedge, xy, alt, embed_coordinates, adjust_core _ p h]
  refine ⟨Prod.ext ?_ rfl, rfl⟩
  change _ = (p.val.1 + sign i * (1 - |-p.val.2.1 / 2|))/2
  simp only [norm, abs_div, abs_neg,
    abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  ring

theorem halves (p : Plane) :
    gap p ≤ -(2 * (halfMap false p).1) ∧ gap p ≤ 2 * (halfMap true p).1 := by
  change gap p ≤ -(2 * ((p.1 + (-1) * (1 - |p.2|))/2)) ∧
    gap p ≤ 2 * ((p.1 + 1 * (1 - |p.2|))/2)
  unfold gap
  constructor <;> linarith [le_abs_self p.1, neg_le_abs p.1]

theorem half_gap (i : Bool) (p : Plane) (h : 0 ≤ 1 - |p.2|) : gap p ≤ 2 * gap (halfMap i p) := by
  change gap p ≤ 2 * (1 - |(p.1 + sign i * (1 - |p.2|))/2| - |p.2|)
  unfold gap
  have a := abs_add_le p.1 (sign i * (1 - |p.2|))
  rw [abs_mul, abs_of_nonneg h, show |sign i| = 1 by cases i <;> simp [sign]] at a
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith

theorem put_thin (i : Bool) {x : Ball} (h : Thin x) : Thin (put i x) := by
  rw [Thin, (put_view i h).1, (put_view i h).2, abs_div,
    abs_of_pos (show (0:ℝ) < 3 by norm_num)]
  have b := bound x
  unfold gap at b
  have t := half_gap i (xy x) (by linarith [abs_nonneg (alt x), abs_nonneg (xy x).1])
  unfold Thin at h
  linarith [abs_nonneg (alt x)]

theorem seam {x y : Ball} (h : Thin x) (k : Thin y)
    (e : xy (put false x) = xy (put true y)) :
    put false x = put true y ∧ gap (xy x) = 0 ∧ gap (xy y) = 0 := by
  have a := (halves (xy x)).1
  have b := (halves (xy y)).2
  rw [← (put_view false h).1, e] at a
  rw [← (put_view true k).1] at b
  have l := bound x
  have r := bound y
  have c := abs_nonneg (alt x)
  have d := abs_nonneg (alt y)
  refine ⟨determine e ?_, by linarith, by linarith⟩
  rw [(put_view _ h).2, (put_view _ k).2, abs_eq_zero.mp (show |alt x| = 0 by linarith),
    abs_eq_zero.mp (show |alt y| = 0 by linarith)]

end Jones.Arborescent.Pillow.Geometry.Screen
