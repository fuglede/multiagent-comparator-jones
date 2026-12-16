import ArborescentTopology.FirstBound

/-!
# Signs of both horizontal coordinates in slice and cone charts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Patch (Diamond)

attribute [local irreducible] Ball.pt wedge slice embed SumBall.chart

theorem slice_sign (s : I) (d : Diamond) :
    (xy (slice s d)).1 = (2 * (s:ℝ) - 1) * (1 - norm d.val) ∧
    ((xy (slice s d)).2 ≤ 0 ↔ 0 ≤ d.val.1) ∧
    (0 ≤ (xy (slice s d)).2 ↔ d.val.1 ≤ 0) := by
  let w := straighten.symm (SumBall.coord s d)
  have e := congrArg Subtype.val (show straighten w = SumBall.coord s d from
    Homeomorph.apply_symm_apply _ _)
  rw [straighten_apply] at e
  have a : stretch w.val.1 w.val.2.2 w.val.2.1 = d.val.1 := (Prod.mk.inj (Prod.mk.inj e).2).1
  have h := stretch_strict w.val.1 w.val.2.2
  have z : stretch w.val.1 w.val.2.2 0 = 0 := by simp [stretch]
  rw [slice, SumBall.chart, Homeomorph.trans_apply, xy_wedge]
  refine ⟨(Prod.mk.inj e).1, ?_, ?_⟩
  · have g := h.le_iff_le (a := 0) (b := w.val.2.1)
    rw [z] at g
    rw [← a, g]
    change -(w.val.2.1) / 2 ≤ 0 ↔ _
    constructor <;> intro k <;> linarith
  · have g := h.le_iff_le (a := w.val.2.1) (b := 0)
    rw [z] at g
    rw [← a, g]
    change 0 ≤ -(w.val.2.1) / 2 ↔ _
    constructor <;> intro k <;> linarith

theorem embed_sign (i : Bool) (x : Ball) :
    0 ≤ sign i * (xy (embed i x)).1 := by
  obtain ⟨⟨s,d⟩, rfl⟩ := slice_onto x
  rw [embed_slice, (slice_sign ..).1, ← mul_assoc]
  refine mul_nonneg ?_ (sub_nonneg.mpr (norm_bounds d).2)
  cases i <;> simp [SumBall.scale, bit, sign] <;> linarith [s.prop.1, s.prop.2]

theorem right_side {x : Ball} (h : 0 ≤ (xy x).1) : ∃ y, embed true y = x := by
  obtain ⟨⟨s,d⟩, rfl⟩ := slice_onto x
  rw [(slice_sign ..).1] at h
  by_cases k : norm d.val = 1
  · exact ⟨slice 0 d, by rw [embed_slice]; exact slice_eq.mpr ⟨rfl, Or.inr k⟩⟩
  have t := sub_pos.mpr (lt_of_le_of_ne (norm_bounds d).2 k)
  have a := nonneg_of_mul_nonneg_left h t
  let v : I := ⟨2*(s:ℝ)-1, a, by linarith [s.prop.2]⟩
  have m : SumBall.scale true v = s := Subtype.ext (by simp [SumBall.scale, bit, v])
  exact ⟨slice v d, by rw [embed_slice, m]⟩

theorem right_disk {x : Ball} (h : 0 < (xy x).1) :
    ∃ r d, pt r (disk true d) = x := by
  obtain ⟨⟨i,r,d⟩,rfl⟩ := conePoint_onto x
  cases i
  · rw [conePoint, ← wedge_point, xy_wedge] at h
    change 0 < -1 * ((r:ℝ) - r * norm d.val) at h
    linarith [mul_le_of_le_one_right r.prop.1 (norm_bounds d).2]
  · exact ⟨r,d,rfl⟩

def Upper (J : Set Ball) : Prop :=
  Collared J ∧ ∀ x, (xy x).2 ≤ 0 → (x ∈ J ↔ x ∈ flat)

def NE (x : Ball) := 0 < (xy x).1 ∧ 0 < (xy x).2

end Jones.Arborescent.Pillow.Geometry.Insertion
