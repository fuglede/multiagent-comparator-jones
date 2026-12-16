import ArborescentTopology.SquareMap

/-!
# Recovering the strand coordinates from the ambient four coordinates
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Three

attribute [local irreducible] Ball.pt wedge hem

def tick (i : Bool) (a : I) : I :=
  ⟨axis i a, by
    unfold axis position
    split <;> constructor <;> linarith [(σ a).prop.1, (σ a).prop.2]⟩

theorem tick_coord (i : Bool) (a : I) : Geometry.coord (tick i a) = sign i * a := by
  cases i <;> simp [Geometry.coord, tick, axis, position, sign, coe_symm_eq] <;> ring

theorem direction_vertex (i b j : Bool) (a c : I) :
    (direction (vertex i b j a c)).val =
      ((sign i * a, sign b * c), -sign j * (1 - max (a:ℝ) c)) := by
  rw [vertex_face]
  change (direction (face (j, tick i a, tick b c))).val = _
  rw [direction_face]
  have e (i : Bool) (a : I) : |sign i * a| = a := by
    cases i <;> simp [sign, abs_of_nonneg a.prop.1]
  simp only [roof, height, tick_coord, e]
  cases j <;> simp [sign]

theorem hem_view (k : Bool) (x : Ball) :
    squareMap (hem k x).val.1.1 = xy x ∧ (hem k x).val.1.2 = alt x := by
  obtain ⟨s, i, b, j, a, c, rfl⟩ := sectors x
  rw [hem_pt, (sector_view ..).1, (sector_view ..).2]
  simp only [cone, times, direction_vertex]
  rw [square_times (s:ℝ) s.prop.1 (sign i * a, sign b * c)]
  change (s * (pinch _).1, s * (pinch _).2) = _ ∧ _
  rw [pinch_signed i b a.prop.1 c.prop.1]
  simp only [Prod.mk.injEq]
  exact ⟨⟨by ring, by ring⟩, by ring⟩

theorem hem_roof (k : Bool) (x : Ball) :
    (hem k x).val.2 = Disk.side k (gap (xy x) - |alt x|) := by
  have a : max |(hem k x).val.1.1.1| |(hem k x).val.1.1.2| + |(hem k x).val.1.2| +
      |(hem k x).val.2| = 1 := (hem k x).prop
  rw [← square_radius, (hem_view ..).1, (hem_view ..).2] at a
  have e : gap (xy x) - |alt x| = |(hem k x).val.2| := by unfold gap; linarith
  rw [e]
  obtain ⟨⟨s, p⟩, rfl⟩ := pt_onto x
  rw [hem_pt]
  cases k <;> simp only [cone, Disk.side, Bool.false_eq_true, ite_false, ite_true, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr s.prop.2)]

def dropHeight (x : Four) : Space := (x.1.1, x.2)

def view (x : RoundThree) : Space :=
  times (gauge (dropHeight x.val))⁻¹ (dropHeight x.val)

theorem view_unit (x : RoundThree) (a : 0 < gauge (dropHeight x.val)) : gauge (view x) = 1 := by
  rw [view, gauge_times _ (inv_pos.mpr a).le, inv_mul_cancel₀ a.ne']

theorem view_round (x : Model) :
    view (round x) = times (gauge (dropHeight x.val))⁻¹ (dropHeight x.val) := by
  let d := (euclidean.length x.val)⁻¹
  have a : 0 < d := inv_pos.mpr (euclidean.positive _ (Measure.nonzero x))
  have e : dropHeight (round x).val = times d (dropHeight x.val) := rfl
  rw [view, e, gauge_times d a.le]
  simp only [times, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ a.ne']

theorem avoid_poles (x : Model) (a : |x.val.1.2| < 1) :
    0 < gauge (dropHeight (round x).val) := by
  let d := (euclidean.length x.val)⁻¹
  have e : dropHeight (round x).val = times d (dropHeight x.val) := rfl
  have b : 0 < d := inv_pos.mpr (euclidean.positive _ (Measure.nonzero x))
  rw [e, gauge_times d b.le]
  apply mul_pos b
  have h : gauge x.val.1 + |x.val.2| = 1 := x.prop
  simp only [gauge, dropHeight] at h ⊢
  linarith

end Jones.Arborescent.Pillow.Geometry.Screen
