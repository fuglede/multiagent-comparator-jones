import ArborescentTopology.ForestDraw

/-!
# A projection of the marked tangle ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Patch (Diamond contract contract_one endpoint)

attribute [local irreducible] Ball.pt wedge slice SumBall.chart

def xy (x : Ball) : Plane :=
  ((wedge.symm x).val.1, -(wedge.symm x).val.2.1 / 2)

def alt (x : Ball) : ℝ := (wedge.symm x).val.2.2

def gap (p : Plane) := 1 - |p.1| - |p.2|

theorem xy_continuous : Continuous xy := by unfold xy; fun_prop
theorem alt_continuous : Continuous alt := by unfold alt; fun_prop
theorem gap_continuous : Continuous gap := by unfold gap; fun_prop

theorem xy_wedge (w : Wedge) : xy (wedge w) = (w.val.1, -w.val.2.1 / 2) := by
  rw [xy, Homeomorph.symm_apply_apply]

theorem alt_wedge (w : Wedge) : alt (wedge w) = w.val.2.2 := by
  rw [alt, Homeomorph.symm_apply_apply]

theorem extent (w : Wedge) :
    gap (xy (wedge w)) - |alt (wedge w)| = 1 - (|w.val.1| + norm w.val.2) := by
  rw [xy_wedge, alt_wedge]
  simp only [gap, norm, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  ring

theorem bound (x : Ball) : |alt x| ≤ gap (xy x) := by
  obtain ⟨w, rfl⟩ := wedge.surjective x
  exact sub_nonneg.mp ((extent w).symm ▸ sub_nonneg.mpr w.prop : 0 ≤ _ - |alt (wedge w)|)

theorem rim (x : Ball) : gap (xy x) = |alt x| ↔ ∃ p, pt 1 p = x := by
  obtain ⟨⟨i, r, d⟩, rfl⟩ := conePoint_onto x
  unfold conePoint
  rw [← sub_eq_zero, ← wedge_point i r d, extent]
  have m : |(wedgePoint (i, r, d)).val.1| + norm (wedgePoint (i, r, d)).val.2 = r := by
    have b := mul_le_of_le_one_right r.prop.1 (norm_bounds d).2
    change |sign i * ((r : ℝ) - r * norm d.val)| + norm (contract r d).val = r
    rw [norm_contract, abs_mul, abs_of_nonneg (sub_nonneg.mpr b)]
    cases i <;> simp [sign]
  rw [m, sub_eq_zero, wedge_point, show (1:ℝ) = r ↔ (1:I) = r from ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩]
  constructor
  · rintro rfl
    exact ⟨_, rfl⟩
  · rintro ⟨p, h⟩
    exact (pt_eq.mp h).1

theorem determine {x y : Ball} (h : xy x = xy y) (a : alt x = alt y) : x = y := by
  apply wedge.symm.injective
  obtain ⟨e, f⟩ := Prod.mk.inj h
  exact Subtype.ext (Prod.ext e (Prod.ext (by linarith) a))

theorem edge_unique {x y : Ball} (h : xy x = xy y) (e : gap (xy x) = 0) : x = y := by
  apply determine h
  have a := bound x
  have b := bound y
  rw [← h] at b
  rw [abs_nonpos_iff.mp (a.trans e.le), abs_nonpos_iff.mp (b.trans e.le)]

def Thin (x : Ball) := 3 * |alt x| ≤ 2 * gap (xy x)

theorem marked (i b : Bool) : xy (pt 1 (mark (i, b))) = (sign i / 2, sign b / 2) ∧
    alt (pt 1 (mark (i, b))) = 0 := by
  rw [← disk_mark, ← wedge_point, xy_wedge, alt_wedge]
  simp only [wedgePoint, norm_endpoint, contract_one]
  simp only [endpoint, Disk.side, sign]
  cases i <;> cases b <;> norm_num

def switch : Ball ≃ₜ Ball := SumBall.chart.symm.trans wedge

theorem switch_fixed : Fixed switch := by
  intro p
  obtain ⟨i, d, rfl⟩ := disk_onto p
  change wedge (SumBall.chart.symm _) = _
  rw [← chart_end, Homeomorph.symm_apply_apply, wedge_point, chart_end]

theorem switch_slice (s : I) (d : Diamond) : switch (slice s d) = wedge (SumBall.coord s d) := by
  rw [slice, switch, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

theorem mirror_view (x : Ball) :
    xy (coneMap reflect x) = (-(xy x).1, (xy x).2) ∧
    alt (coneMap reflect x) = alt x := by
  obtain ⟨w, rfl⟩ := wedge.surjective x
  rw [reflect_wedge, xy_wedge, xy_wedge, alt_wedge, alt_wedge]
  exact ⟨rfl, rfl⟩

end Jones.Arborescent.Pillow.Geometry.Screen
