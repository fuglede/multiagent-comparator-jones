import ArborescentTopology.Shadows

/-!
# Projected coordinates on the eight marked sectors of the boundary
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Patch

attribute [local irreducible] Ball.pt wedge disk

def vertex (i b j : Bool) (a c : I) := disk i (polygon ((b, j), σ a, c))

def faceAt (j : Bool) (x y : ℝ) : Boundary := if j then back x y else front x y

def axis (i : Bool) (a : I) := position i (σ a : I)

theorem axis_flip (i : Bool) (a : I) : axis (!i) a = 1 - axis i a := by
  cases i <;> simp [axis, position]

theorem vertex_face (i b j : Bool) (a c : I) :
    vertex i b j a c = faceAt j (axis i a) (axis b c) := by
  rw [vertex, disk_polygon, endProj]
  have e : (1 - Disk.side b (c:ℝ)) / 2 = axis b c := by
    cases b <;> simp [Disk.side, axis, position, coe_symm_eq]
    ring
  cases j <;> simp only [sector, angle, Disk.twiceAngle, faceAt, Bool.false_eq_true,
    ite_true, ite_false, back_eq, front]
  · change proj (axis i a, (1 - Disk.side b (c:ℝ)) / 2) = _
    rw [e]
  · change proj (axis i a, -(1 - Disk.side b (c:ℝ)) / 2) = _
    rw [neg_div, e]

theorem sectors (x : Ball) : ∃ s i b j a c, pt s (vertex i b j a c) = x := by
  obtain ⟨⟨i, s, d⟩, rfl⟩ := conePoint_onto x
  obtain ⟨⟨⟨b, j⟩, r, c⟩, rfl⟩ := polygon_onto d
  exact ⟨s, i, b, j, σ r, c, by simp only [vertex, conePoint, symm_symm]⟩

def planar (a c : ℝ) := a - min a c / 2

theorem sector_view (s : I) (i b j : Bool) (a c : I) :
    xy (pt s (vertex i b j a c)) =
      (s * sign i * planar a c, s * sign b * planar c a) ∧
    alt (pt s (vertex i b j a c)) = -(s:ℝ) * sign j * (1 - max (a:ℝ) c) := by
  let z : Sectors := ((b, j), σ a, c)
  have h := (Disk.image (valid z)).1
  simp only [Disk.unsigned, mag_eq, Disk.forward] at h
  obtain ⟨u, v⟩ := Prod.mk.inj h
  have e : Disk.clip ((sector z).r + (sector z).w - 1) = (c:ℝ) - min (a:ℝ) c := by
    simp only [z, sector, coe_symm_eq, Disk.clip, min_def]
    grind
  have f (i : Bool) (x : ℝ) : Disk.side i x = -sign i * x := by
    cases i <;> simp [Disk.side, sign]
  change xy (pt s (disk i (polygon z))) = _ ∧ alt (pt s (disk i (polygon z))) = _
  rw [← wedge_point, xy_wedge, alt_wedge]
  simp only [wedgePoint, norm, polygon, u, v, contract]
  simp only [Disk.point, Disk.forward, e, f]
  simp only [z, sector, coe_symm_eq, min_comm (c:ℝ) (a:ℝ),
    planar, Prod.mk.injEq]
  rw [show max (a:ℝ) c = (a:ℝ) + c - min (a:ℝ) c by linarith [min_add_max (a:ℝ) c]]
  exact ⟨⟨by ring, by ring⟩, by ring⟩

end Jones.Arborescent.Pillow.Geometry.Screen
