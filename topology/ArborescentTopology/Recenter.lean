import ArborescentTopology.Caps

/-!
# Straightening the bend of a single cap in the double cone
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

def room (d : Plane) := 1 - norm d

def recenter (d : Plane) (x : ℝ) :=
  max x (min (x + (1/2 - |d.1|)) (min (2*x + room d) ((room d + x)/2)))

theorem recenter_strict (d : Plane) : StrictMono (recenter d) := by
  intro u v h
  simp only [recenter, min_def, max_def]
  grind

theorem recenter_boundary {d : Plane} {x : ℝ} (h : |x| + norm d = 1) :
    recenter d x = x := by
  have b : |x| = room d := by rw [room]; linarith
  rw [recenter, ← b]
  simp only [abs_eq_max_neg, min_def, max_def]
  grind

theorem recenter_iff (d : Plane) (x : ℝ) :
    |recenter d x| + norm d ≤ 1 ↔ |x| + norm d ≤ 1 := by
  by_cases a : norm d ≤ 1
  · have u : 0 ≤ room d := sub_nonneg.mpr a
    have l : recenter d (-room d) = -room d := recenter_boundary (by
      rw [abs_neg, abs_of_nonneg u, room]; ring)
    have r : recenter d (room d) = room d := recenter_boundary (by
      rw [abs_of_nonneg u, room]; ring)
    have k (t : ℝ) : |t| + norm d ≤ 1 ↔ -room d ≤ t ∧ t ≤ room d := by
      rw [← abs_le, room, le_sub_iff_add_le]
    rw [k, k, ← (recenter_strict d).le_iff_le (a := -room d) (b := x),
      ← (recenter_strict d).le_iff_le (a := x) (b := room d), l, r]
  exact iff_of_false (by linarith [abs_nonneg (recenter d x)]) (by linarith [abs_nonneg x])

def pushBar (p : Wedge) : Wedge :=
  ⟨(recenter p.val.2 p.val.1, p.val.2), (recenter_iff ..).mpr p.prop⟩

theorem pushBar_continuous : Continuous pushBar := by
  apply Continuous.subtype_mk
  unfold recenter room norm
  fun_prop

theorem pushBar_bijective : Function.Bijective pushBar := by
  constructor
  · rintro ⟨⟨x, d⟩, h⟩ ⟨⟨y, e⟩, k⟩ a
    simp only [pushBar, Subtype.ext_iff, Prod.mk.injEq] at a
    obtain ⟨p, rfl⟩ := a
    exact Subtype.ext (Prod.ext ((recenter_strict d).injective p) rfl)
  rintro ⟨⟨x, d⟩, h⟩
  change |x| + norm d ≤ 1 at h
  have u : 0 ≤ room d := by rw [room]; linarith [abs_nonneg x]
  have c : Continuous (recenter d) := by unfold recenter; fun_prop
  have l : recenter d (-room d) = -room d := recenter_boundary (by
    rw [abs_neg, abs_of_nonneg u, room]; ring)
  have r : recenter d (room d) = room d := recenter_boundary (by
    rw [abs_of_nonneg u, room]; ring)
  obtain ⟨v, e⟩ := intermediate_value_univ (-room d) (room d) c
    (show x ∈ Set.Icc _ _ by rw [l, r]; exact abs_le.mp (by rw [room]; linarith))
  exact ⟨⟨(v, d), (recenter_iff ..).mp (e.symm ▸ h)⟩, Subtype.ext (Prod.ext e rfl)⟩

def centerMap : Wedge ≃ₜ Wedge :=
  (Equiv.ofBijective pushBar pushBar_bijective).toHomeomorphOfContinuousClosed
    pushBar_continuous pushBar_continuous.isClosedMap

theorem centerMap_end (i : Bool) (d : Diamond) :
    centerMap (wedgePoint (i, 1, d)) = wedgePoint (i, 1, d) := by
  let p := wedgePoint (i, 1, d)
  have a : |p.val.1| + norm p.val.2 = 1 := by
    have k := sub_nonneg.mpr (norm_bounds d).2
    cases i <;> simp [p, wedgePoint, sign, contract_one, abs_of_nonneg k]
    rw [abs_of_nonpos (sub_nonpos.mpr (norm_bounds d).2)]
    ring
  exact Subtype.ext (Prod.ext (recenter_boundary a) rfl)

def bendMap : Ball ≃ₜ Ball := (wedge.symm.trans centerMap).trans wedge

theorem bend_wedge (i : Bool) (r : I) (d : Diamond) :
    bendMap (Ball.pt r (disk i d)) = wedge (pushBar (wedgePoint (i, r, d))) := by
  rw [← wedge_point]
  change wedge (centerMap (wedge.symm (wedge _))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem bend_fixed : Ball.Fixed bendMap := by
  intro p
  obtain ⟨i, d, rfl⟩ := disk_onto p
  rw [bend_wedge, ← wedge_point]
  exact congrArg wedge (centerMap_end _ _)

end Jones.Arborescent.Pillow.Geometry.SumBall
