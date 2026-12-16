import ArborescentTopology.Pairing
import ArborescentTopology.Polar

/-!
# The two attaching disks of a tangle ball

Cut the marked sphere at u=1/2. Parametrize the two closed disks by
the same diamond so that J interchanges them without changing disk
coordinates. Their common rim is the boundary of the diamond.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

def norm (x : Plane) := (|x.1| + 2 * |x.2|) / 2

theorem norm_bounds (x : Diamond) : 0 ≤ norm x.val ∧ norm x.val ≤ 1 := by
  unfold norm
  constructor <;> linarith [abs_nonneg x.val.1, abs_nonneg x.val.2, x.prop]

theorem norm_one (z : Sectors) : norm (polygon z).val = 1 ↔ (sector z).r = 1 := by
  have a := (Disk.image (valid z)).1
  simp only [Disk.unsigned, mag_eq, Disk.forward] at a
  obtain ⟨u, v⟩ := Prod.mk.inj a
  have h := (valid z).1.2
  have k := (valid z).2.1
  simp only [norm, polygon, u, v, Disk.clip]
  grind

def position (i : Bool) (r : ℝ) := if i then 1 - r / 2 else r / 2

private theorem bounds (i : Bool) {r : ℝ} (h : Strip.interval r) :
    Strip.interval (position i r) := by
  unfold position
  split <;> constructor <;> linarith [h.1, h.2]

private theorem position_eq {i j : Bool} {r s : ℝ}
    (a : Strip.interval r) (b : Strip.interval s) :
    position i r = position j s ↔ column r = column s ∧ (i = j ∨ r = 1) := by
  simp only [position, column]
  unfold Strip.interval at a b
  grind

private theorem position_end (i : Bool) {r : ℝ} (a : Strip.interval r) :
    (position i r = 0 ∨ position i r = 1) ↔ (column r = 0 ∨ column r = 1) := by
  simp only [position, column]
  unfold Strip.interval at a
  grind

def endProj (i : Bool) (z : Sectors) := proj (position i (sector z).r, angle (sector z))

theorem endProj_eq (i j : Bool) (z w : Sectors) :
    endProj i z = endProj j w ↔
      polygon z = polygon w ∧ (i = j ∨ norm (polygon z).val = 1) := by
  have p : polygon z = polygon w ↔ pin (sector z) = pin (sector w) :=
    Subtype.ext_iff.trans (pin_eq (valid z) (valid w)).symm
  let r := (sector z).r
  let s := (sector w).r
  let u := angle (sector z)
  let v := angle (sector w)
  rw [p, norm_one, endProj, endProj, pin, pin, proj_eq, proj_eq,
    Strip.seams (x := (position i r, u)) (y := (position j s, v))
      (bounds i (valid z).1) (bounds j (valid w).1),
    Strip.seams (x := (column r, u)) (y := (column s, v))
      (column_bounds (valid z).1).1 (column_bounds (valid w).1).1]
  simp only [Strip.Seam]
  rw [position_eq (valid z).1 (valid w).1, position_end i (valid z).1]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

private def pick (x : Diamond) := Function.surjInv polygon_onto x

def disk (i : Bool) (x : Diamond) := endProj i (pick x)

theorem disk_polygon (i : Bool) (z : Sectors) : disk i (polygon z) = endProj i z :=
  (endProj_eq _ _ _ _).mpr ⟨Function.rightInverse_surjInv polygon_onto _, Or.inl rfl⟩

theorem disk_eq {i j : Bool} {x y : Diamond} :
    disk i x = disk j y ↔ x = y ∧ (i = j ∨ norm x.val = 1) := by
  obtain ⟨z, rfl⟩ := polygon_onto x
  obtain ⟨w, rfl⟩ := polygon_onto y
  rw [disk_polygon, disk_polygon, endProj_eq]

theorem disk_continuous (i : Bool) : Continuous (disk i) := by
  apply polygon_quotient.continuous_iff.mpr
  rw [show disk i ∘ polygon = endProj i from funext (disk_polygon i)]
  apply continuous_prod_of_discrete_left.mpr
  rintro ⟨j, k⟩
  apply projection.continuous.comp
  cases i <;> cases j <;> cases k <;> simp only [position, angle, sector, Disk.twiceAngle,
    Disk.side, ite_true, ite_false, Bool.false_eq_true] <;> fun_prop

theorem disk_onto (p : Boundary) : ∃ i x, disk i x = p := by
  obtain ⟨⟨u, v⟩, h, rfl⟩ := Strip.onto periods p
  change Strip.interval u at h
  obtain ⟨i, r, hr, k⟩ : ∃ i r, Strip.interval r ∧ position i r = u := by
    rcases le_total (2 * u) 1 with a | a
    · exact ⟨false, 2 * u, ⟨by linarith [h.1], a⟩, by simp [position]⟩
    · exact ⟨true, 2 * (1 - u), ⟨by linarith [h.2], by linarith⟩, by simp [position]⟩
  obtain ⟨j, l, w⟩ := period_reduce v
  obtain ⟨x, b, e, f⟩ := Disk.angles (a := 2 * (v - 2 * j)) hr (by linarith) (by linarith)
  obtain ⟨z, rfl⟩ := sectors_cover b
  refine ⟨i, polygon z, ?_⟩
  rw [disk_polygon, endProj, angle, f, e, k]
  convert vertical u v (-j) using 2
  exact Prod.ext rfl (by dsimp; push_cast; ring)

theorem reflect_disk (i : Bool) (x : Diamond) : reflect (disk i x) = disk (!i) x := by
  obtain ⟨z, rfl⟩ := polygon_onto x
  rw [disk_polygon, disk_polygon, endProj, endProj]
  change onSphere reflection (proj _) = _
  rw [reflection_proj]
  cases i <;> simp [Pillow.J, position]

theorem disk_mark (i b : Bool) : disk i (endpoint b) = mark (i, b) := by
  let z : Sectors := ((b, false), 0, 1)
  have e : endpoint b = polygon z := Subtype.ext (Disk.marked b false).symm
  rw [e, disk_polygon, endProj]
  cases i <;> cases b <;>
    norm_num [z, sector, position, angle, Disk.twiceAngle, Disk.side, mark, face, bit, front]

end Jones.Arborescent.Pillow.Geometry.SumBall
