import ArborescentTopology.Double
import Proofs.ConwayDisk

/-!
# A closed disk on the actual boundary

The right-hand patch has u ≥ 1/3 in strip coordinates. Its four
angular sectors map both to the pillowcase and to the plane. We check
the precise fibres, including the end circle and the fold, and get
a homeomorphism with the diamond |X| + 2|Y| ≤ 2.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Patch

open Topology unitInterval

abbrev Sectors := (Bool × Bool) × I × I
abbrev Diamond := {p : Plane // |p.1| + 2 * |p.2| ≤ 2}

def sector (z : Sectors) : Disk.Coord ℝ := ⟨z.2.1, z.2.2, z.1.1, z.1.2⟩

theorem valid (z : Sectors) : Disk.Good (sector z) := ⟨z.2.1.prop, z.2.2.prop⟩

theorem sectors_cover {x : Disk.Coord ℝ} (h : Disk.Good x) : ∃ z, sector z = x :=
  ⟨((x.i, x.j), ⟨x.r, h.1⟩, ⟨x.w, h.2⟩), rfl⟩

theorem mag_eq (x : ℝ) : Disk.mag x = |x| := by
  by_cases h : 0 ≤ x
  · simp [Disk.mag, h, abs_of_nonneg h]
  · simp [Disk.mag, h, abs_of_neg (not_le.mp h)]

private theorem clip_eq (x : ℝ) : Disk.clip x = max 0 x := by
  by_cases h : 0 ≤ x
  · simp [Disk.clip, h]
  · simp [Disk.clip, h, max_eq_left (not_le.mp h).le]

def polygon (z : Sectors) : Diamond :=
  ⟨Disk.point (sector z), by
    simpa only [Disk.diamond, mag_eq] using (Disk.image (valid z)).2⟩

theorem polygon_continuous : Continuous polygon := by
  apply continuous_prod_of_discrete_left.mpr
  rintro ⟨i, j⟩
  apply Continuous.subtype_mk
  cases i <;> cases j <;> simp only [sector, Disk.point, Disk.forward,
    Disk.side, clip_eq, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

theorem polygon_onto : Function.Surjective polygon := by
  rintro ⟨p, hp⟩
  obtain ⟨x, hx, rfl⟩ := Disk.onto p (by simpa only [Disk.diamond, mag_eq] using hp)
  obtain ⟨z, rfl⟩ := sectors_cover hx
  exact ⟨z, rfl⟩

theorem polygon_quotient : IsQuotientMap polygon :=
  .of_surjective_continuous polygon_onto polygon_continuous

def column (r : ℝ) := 1 - 2 * r / 3

theorem column_bounds {r : ℝ} (h : Strip.interval r) :
    Strip.interval (column r) ∧ 1 ≤ 3 * column r := by
  unfold column
  exact ⟨⟨by linarith [h.2], by linarith [h.1]⟩, by linarith [h.2]⟩

def angle (x : Disk.Coord ℝ) := Disk.twiceAngle x / 2

theorem angle_bounds {x : Disk.Coord ℝ} (h : Disk.Good x) :
    -2 ≤ Disk.twiceAngle x ∧ Disk.twiceAngle x ≤ 2 := by
  unfold Disk.twiceAngle Disk.side
  split_ifs <;> constructor <;> linarith [h.2.1, h.2.2]

def pin (x : Disk.Coord ℝ) : Boundary := proj (column x.r, angle x)

theorem pin_continuous : Continuous (pin ∘ sector) := by
  apply continuous_prod_of_discrete_left.mpr
  rintro ⟨i, j⟩
  apply projection.continuous.comp
  cases i <;> cases j <;> simp only [sector, column, angle, Disk.twiceAngle,
    Disk.side, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

private theorem turns {x y : ℝ} {k : ℤ} (a : -2 ≤ x ∧ x ≤ 2)
    (b : -2 ≤ y ∧ y ≤ 2) (e : x / 2 = y / 2 + 2 * (k : ℝ)) :
    x = y ∨ x = -2 ∧ y = 2 ∨ x = 2 ∧ y = -2 := by
  have l : (-1 : ℝ) ≤ k := by linarith [a.1, b.2]
  have u : (k : ℝ) ≤ 1 := by linarith [a.2, b.1]
  have p : -1 ≤ k := by exact_mod_cast l
  have q : k ≤ 1 := by exact_mod_cast u
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
  · right; left; simp only [Int.cast_neg, Int.cast_one] at e
    constructor <;> linarith [a.1, b.2]
  · left; simp only [Int.cast_zero] at e; linarith
  · right; right; simp only [Int.cast_one] at e
    constructor <;> linarith [a.2, b.1]

theorem pin_eq {x y : Disk.Coord ℝ} (a : Disk.Good x) (b : Disk.Good y) :
    pin x = pin y ↔ Disk.point x = Disk.point y := by
  rw [pin, pin, proj_eq, Disk.folded a b,
    Strip.seams (x := (column x.r, angle x)) (y := (column y.r, angle y))
      (column_bounds a.1).1 (column_bounds b.1).1]
  simp only [Strip.Seam, angle, column, Disk.Fold]
  constructor
  · rintro ⟨e, k, f | ⟨h, f⟩⟩
    · refine ⟨by linarith, ?_⟩
      rcases turns (angle_bounds a) (angle_bounds b) f with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
    · have h₀ : x.r = 0 := by rcases h with h | h <;> linarith [a.1.2]
      refine ⟨by linarith, ?_⟩
      have l := angle_bounds b
      rw [← neg_div] at f
      rcases turns (angle_bounds a) ⟨by linarith [l.2], by linarith [l.1]⟩ f with g | g | g
      · exact Or.inr (Or.inr (Or.inr ⟨h₀, g⟩))
      · left; linarith [g.1, g.2]
      · left; linarith [g.1, g.2]
  · rintro ⟨e, f | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩⟩ <;> refine ⟨by rw [e], ?_⟩
    · exact ⟨0, Or.inl (by simp [f])⟩
    · exact ⟨-1, Or.inl (by norm_num [p, q])⟩
    · exact ⟨1, Or.inl (by norm_num [p, q])⟩
    · exact ⟨0, Or.inr ⟨Or.inr (by simp [p]), by simp [q, neg_div]⟩⟩

def region : Set Boundary := Set.range (pin ∘ sector)
abbrev Support := ↥region

def surface (z : Sectors) : Support := ⟨pin (sector z), z, rfl⟩

theorem surface_quotient : IsQuotientMap surface :=
  .of_surjective_continuous (by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩) (pin_continuous.subtype_mk _)

theorem closed_region : IsClosed region := (isCompact_range pin_continuous).isClosed

theorem chart_exists : ∃ e : Diamond ≃ₜ Support, ∀ z, e (polygon z) = surface z := by
  refine common_quotient polygon_quotient surface_quotient ?_
  intro x y
  rw [Subtype.ext_iff, Subtype.ext_iff]
  exact (pin_eq (valid x) (valid y)).symm

def chart : Diamond ≃ₜ Support := chart_exists.choose

theorem chart_point {x : Disk.Coord ℝ} (h : Disk.Good x)
    {p : Diamond} (e : p.val = Disk.point x) : (chart p).val = pin x := by
  obtain ⟨z, rfl⟩ := sectors_cover h
  have hp : p = polygon z := Subtype.ext e
  rw [hp, chart, chart_exists.choose_spec]
  rfl

end Jones.Arborescent.Pillow.Geometry.Patch
