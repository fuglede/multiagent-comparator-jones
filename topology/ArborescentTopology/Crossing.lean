import ArborescentTopology.Ambient

/-!
# One transverse crossing for a shear

The third coordinate is time in the collar. Projection forgets the
second coordinate of the diamond. We compute the tracks of both
marks, prove that they are disjoint embedded arcs, and identify the
only double point. The formulas on an open neighbourhood of that
point are affine lines with slopes of opposite sign.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Patch

open Topology unitInterval

attribute [local irreducible] rotate

def third : I := ⟨1 / 3, by constructor <;> norm_num⟩

private theorem third_le : third ≤ half := by
  change (1 / 3 : ℝ) ≤ 1 / 2
  norm_num

def track (inv b : Bool) (t : I) := rotate (Disk.side inv (t : ℝ)) (endpoint b)

def arc (inv b : Bool) (t : I) : Space := ((track inv b t).val, t)

def diagram (p : Space) : Plane := (p.1.1, p.2)

theorem track_motion (inv b : Bool) (t : I) :
    embed (track inv b t) = motion (Disk.side inv (t : ℝ)) (mark (true, b)) := by
  rw [← endpoint_mark]
  exact (motion_inside _ _).symm

theorem arc_continuous (inv b : Bool) : Continuous (arc inv b) := by
  have c : Continuous (fun t : I => Disk.side inv (t : ℝ)) := by
    cases inv <;> simp only [Disk.side, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have d : Continuous (track inv b) :=
    (rotate_continuous c).comp (continuous_id.prodMk continuous_const)
  exact (continuous_subtype_val.comp d).prodMk continuous_subtype_val

theorem arc_embedding (inv b : Bool) : IsEmbedding (arc inv b) :=
  ((arc_continuous inv b).isClosedEmbedding
    (fun _ _ h => Subtype.ext (congrArg Prod.snd h))).isEmbedding

theorem disjoint_arcs (inv : Bool) (t s : I) : arc inv false t ≠ arc inv true s := by
  intro e
  have eq : t = s := Subtype.ext (congrArg Prod.snd e)
  subst s
  have h : track inv false t = track inv true t := Subtype.ext (congrArg Prod.fst e)
  have f := congrArg (rotate (-Disk.side inv (t : ℝ))) h
  simp only [track, rotate_add, neg_add_cancel, rotate_zero] at f
  have g := congrArg (fun p : Diamond => p.val.1) f
  norm_num [endpoint, Disk.side] at g

private def quadrant (inv i : Bool) (w : I) : Sectors := ((i, inv), half, w)

private theorem third_chart (inv i : Bool) (w : I) :
    (polar third (phase (angle (sector (quadrant inv i w))))).val =
      ((2/3 : ℝ) * Disk.side i ((w : ℝ) + Disk.clip ((w : ℝ) - 1/2)),
       (2/3 : ℝ) * Disk.side inv (1/2 - Disk.clip ((w : ℝ) - 1/2))) := by
  rw [polar_inner third_le]
  have h := ring_point (quadrant inv i w)
  change ringAt half _ = _ at h
  rw [h]
  simp only [contract, factor_inner third_le, polygon, sector, quadrant, half,
    Disk.point, Disk.forward]
  unfold third
  rw [show (1/2 : ℝ) + (w : ℝ) - 1 = (w : ℝ) - 1/2 by ring]
  ring_nf

theorem endpoint_polar : polar third 0 = endpoint false := by
  have h := third_chart false false 1
  have a : angle (sector (quadrant false false 1)) = 0 := by
    norm_num [angle, sector, quadrant, Disk.twiceAngle, Disk.side]
  rw [a, show phase 0 = 0 from rfl] at h
  apply Subtype.ext
  rw [h]
  norm_num [Disk.side, Disk.clip, endpoint]

theorem track_first (inv : Bool) (t : I) :
    track inv false t = polar third (phase (Disk.side inv (t : ℝ))) := by
  rw [track, ← endpoint_polar, rotate_polar, amount_core third_le, mul_one, zero_add]

theorem track_other (inv : Bool) (t : I) :
    track inv true t = turn (track inv false t) := by
  have e : endpoint true = turn (endpoint false) := by
    apply Subtype.ext
    simp [endpoint, turn, neg, Disk.side]
  rw [track, track, e, ← endpoint_polar, ← polar_opposite, rotate_polar,
    rotate_polar, ← polar_opposite, add_right_comm]

private theorem first_formula (inv : Bool) (t : I) :
    let w := |1 - 2 * (t : ℝ)|
    let c := Disk.clip ((w : ℝ) - 1/2)
    (track inv false t).val = ((2/3 : ℝ) *
      (if 2 * (t : ℝ) ≤ 1 then w + c else -(w + c)), (2/3 : ℝ) * Disk.side inv (1/2 - c)) := by
  rw [track_first]
  dsimp only
  split
  next h =>
    let w : I := ⟨1 - 2 * (t : ℝ), by constructor <;> linarith [t.prop.1]⟩
    have e : angle (sector (quadrant inv false w)) = Disk.side inv (t : ℝ) := by
      cases inv <;> simp [angle, sector, quadrant, Disk.twiceAngle, Disk.side, w]; ring
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * (t : ℝ)), ← e]
    exact third_chart inv false w
  next h =>
    let w : I := ⟨-(1 - 2 * (t : ℝ)), by constructor <;> linarith [t.prop.2]⟩
    have e : angle (sector (quadrant inv true w)) = Disk.side inv (t : ℝ) := by
      cases inv <;> simp [angle, sector, quadrant, Disk.twiceAngle, Disk.side, w]; ring
    rw [abs_of_neg (by linarith : 1 - 2 * (t : ℝ) < 0), ← e]
    exact third_chart inv true w

private theorem x_zero (inv : Bool) (t : I) : (track inv false t).val.1 = 0 ↔ t = half := by
  rw [first_formula, Subtype.ext_iff]
  simp only [half, Disk.clip]
  have := abs_nonneg (1 - 2 * (t : ℝ))
  have a := abs_eq_zero (a := 1 - 2 * (t : ℝ))
  grind

/-- All equalities are between points of the projected arcs. The two
time parameters are initially independent. -/
theorem crossing_unique (inv : Bool) (t s : I) :
    diagram (arc inv false t) = diagram (arc inv true s) ↔ t = half ∧ s = half := by
  simp only [diagram, arc, Prod.mk.injEq]
  constructor
  · rintro ⟨x, e⟩
    obtain rfl := Subtype.ext e
    rw [track_other] at x
    change (track inv false t).val.1 = -(track inv false t).val.1 at x
    have k := (x_zero inv t).mp (by linarith)
    exact ⟨k, k⟩
  · rintro ⟨rfl, rfl⟩
    rw [track_other]
    exact ⟨by simp [turn, neg, (x_zero inv half).mpr rfl], rfl⟩

theorem linear_crossing (inv : Bool) (t : I) (l : 1/4 < (t : ℝ)) (h : (t : ℝ) < 3/4) :
    arc inv false t = (((2/3 : ℝ) * (1 - 2 * (t : ℝ)), Disk.side inv (1/3 : ℝ)), (t : ℝ)) ∧
    arc inv true t = (((2/3 : ℝ) * (2 * (t : ℝ) - 1), -Disk.side inv (1/3 : ℝ)), (t : ℝ)) := by
  have c : Disk.clip (|1 - 2 * (t : ℝ)| - 1/2) = 0 := by
    have q : |1 - 2 * (t : ℝ)| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [Disk.clip, ite_eq_right (by linarith)]
  simp only [arc, track_other, turn, first_formula, c, neg, Prod.mk.injEq, and_true]
  cases inv <;> simp only [Disk.side, Bool.false_eq_true, ite_true, ite_false]
  all_goals split <;> first
    | rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * (t : ℝ))]; constructor <;> constructor <;> ring
    | rw [abs_of_neg (by linarith : 1 - 2 * (t : ℝ) < 0)]; constructor <;> constructor <;> ring

end Jones.Arborescent.Pillow.Geometry.Patch
