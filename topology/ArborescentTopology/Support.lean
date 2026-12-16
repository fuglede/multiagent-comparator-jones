import ArborescentTopology.Patch
import ArborescentTopology.Sphere

/-!
# Support and core of the terminal shear

The two right marks have planar coordinates (±1,0). The shear fixes
the complement of the patch and acts by central inversion on the core.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Patch

open unitInterval

def shear : Boundary → Boundary := Strip.twist periods false 1

theorem shear_strip {u : ℝ} (h : Strip.interval u) (v : ℝ) :
    shear (proj (u, v)) = proj (u, v + Strip.rho u) := by
  rw [shear, Strip.descend periods false 1 _ h]
  simp [Strip.shiftY, Strip.slide]

theorem period_reduce (v : ℝ) : ∃ k : ℤ, -1 ≤ v - 2 * k ∧ v - 2 * k ≤ 1 := by
  obtain ⟨k, l, u⟩ := periods (v + 1)
  exact ⟨k, by linarith, by linarith⟩

theorem vertical (u v : ℝ) (k : ℤ) : proj (u, v + 2 * k) = proj (u, v) :=
  proj_eq.mpr ⟨⟨0, k⟩, Or.inl (by simp [period])⟩

theorem region_iff {u : ℝ} (h : Strip.interval u) (v : ℝ) :
    proj (u, v) ∈ region ↔ 1 ≤ 3 * u := by
  constructor
  · rintro ⟨z, e⟩
    have d := (Strip.seams (x := (column (sector z).r, angle (sector z))) (y := (u, v))
      (column_bounds (valid z).1).1 h).mp (proj_eq.mp e)
    have g : column (sector z).r = u := d.1
    rw [← g]
    exact (column_bounds (valid z).1).2
  · intro l
    obtain ⟨k, a, b⟩ := period_reduce v
    have c : Strip.interval (3 * (1 - u) / 2) := ⟨by linarith [h.2], by linarith⟩
    obtain ⟨x, d, p, q⟩ := Disk.angles (a := 2 * (v - 2 * k)) c (by linarith) (by linarith)
    obtain ⟨z, rfl⟩ := sectors_cover d
    refine ⟨z, ?_⟩
    change pin (sector z) = _
    rw [pin, column, p, angle, q]
    convert vertical u v (-k) using 2
    simp only [Int.cast_neg, Prod.mk.injEq]
    constructor <;> ring

theorem supported (p : Boundary) (h : p ∉ region) : shear p = p := by
  obtain ⟨⟨u, v⟩, hu, rfl⟩ := Strip.onto periods p
  have b : 3 * u ≤ 1 := (not_le.mp (fun a => h ((region_iff hu v).mpr a))).le
  rw [shear_strip hu, Strip.rho, ite_eq_left b, add_zero]

theorem shear_region (p : Boundary) : shear p ∈ region ↔ p ∈ region := by
  obtain ⟨⟨u, v⟩, hu, rfl⟩ := Strip.onto periods p
  rw [shear_strip hu, region_iff hu, region_iff hu]

def turn (p : Diamond) : Diamond :=
  ⟨neg p.val, by simpa only [neg, abs_neg] using p.prop⟩

def Inner (p : Diamond) := 2 * |p.val.2| ≤ 1 ∧ 2 * |p.val.1| + 4 * |p.val.2| ≤ 3

theorem inner_iff (z : Sectors) : Inner (polygon z) ↔ 2 * (sector z).r ≤ 1 := by
  simpa only [Inner, polygon, mag_eq] using (Disk.inner (valid z)).symm

theorem core (p : Diamond) (h : Inner p) :
    shear (chart p).val = (chart (turn p)).val := by
  obtain ⟨z, rfl⟩ := polygon_onto p
  have t := (inner_iff z).mp h
  have a := (column_bounds (valid z).1).1
  have b : 2 ≤ 3 * column (sector z).r := by unfold column; linarith
  have c : Strip.rho (column (sector z).r) = 1 := by
    rw [Strip.rho, ite_eq_right (by linarith), ite_eq_left b]
  rw [chart_point (valid z) (p := polygon z) rfl, pin, shear_strip a, c,
    chart_point (x := Disk.half (sector z)) (valid z)
      (p := turn (polygon z)) (Disk.turn (sector z)).symm, pin]
  unfold angle
  rw [Disk.turn_angle]
  change proj (_, _) = proj (column (sector z).r, _)
  split
  · apply congrArg proj
    exact Prod.ext rfl (by dsimp; ring)
  · symm
    convert vertical (column (sector z).r) (Disk.twiceAngle (sector z) / 2 + 1) (-1) using 2
    exact Prod.ext rfl (by dsimp; push_cast; ring)

def endpoint (b : Bool) : Diamond :=
  ⟨(Disk.side b 1, 0), by cases b <;> norm_num [Disk.side]⟩

theorem endpoint_mark (b : Bool) : (chart (endpoint b)).val = mark (true, b) := by
  let x : Disk.Coord ℝ := ⟨0, 1, b, false⟩
  have a : Disk.Good x := ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  rw [chart_point a (p := endpoint b) (Disk.marked b false).symm]
  cases b <;> norm_num [x, pin, angle, Disk.twiceAngle, Disk.side, column, mark, face, bit, front]

theorem shear_marks (b : Bool) :
    shear (mark (false, b)) = mark (false, b) ∧ shear (mark (true, b)) = mark (true, !b) := by
  constructor
  · apply supported
    change proj ((0 : ℝ), (bit b : ℝ)) ∉ region
    rw [region_iff ⟨le_rfl, zero_le_one⟩]
    norm_num
  · have a : Inner (endpoint b) := by cases b <;> norm_num [Inner, endpoint, Disk.side]
    have e : turn (endpoint b) = endpoint (!b) := by
      cases b <;> apply Subtype.ext <;> simp [turn, endpoint, neg, Disk.side]
    rw [← endpoint_mark, ← endpoint_mark, core _ a, e]

end Jones.Arborescent.Pillow.Geometry.Patch
