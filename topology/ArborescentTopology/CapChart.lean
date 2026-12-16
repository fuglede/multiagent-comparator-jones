import ArborescentTopology.Strands

/-!
# The crossbar of a vertical cap in the slice coordinates
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

def quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩

def bar (t : I) : Diamond :=
  ⟨(1 - 2 * (t : ℝ), 0), by
    have h : |1 - 2 * (t : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [t.prop.2], by linarith [t.prop.1]⟩
    rw [abs_zero]
    linarith⟩

theorem bar_norm (t : I) : norm (bar t).val ≤ 1 / 2 := by
  have h : |1 - 2 * (t : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [t.prop.2], by linarith [t.prop.1]⟩
  simp only [norm, bar, abs_zero]
  linarith

theorem disk_bar (i : Bool) (t : I) : disk i (bar t) = Three.vertical i t := by
  obtain ⟨b, u, k⟩ : ∃ (b : Bool) (u : I), Disk.side b (u : ℝ) = 1 - 2 * (t : ℝ) := by
    rcases le_total (2 * (t : ℝ)) 1 with h | h
    · exact ⟨false, ⟨1 - 2 * (t : ℝ), by constructor <;> linarith [t.prop.1]⟩, rfl⟩
    exact ⟨true, ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.prop.2]⟩,
      by simp [Disk.side]⟩
  have a : bar t = polygon ((b, false), 0, u) := by
    apply Subtype.ext
    have z : Disk.clip (0 + (u : ℝ) - 1) = 0 := by
      unfold Disk.clip
      split <;> linarith [u.prop.2]
    have w : ((0 : I) : ℝ) = 0 := rfl
    simp only [bar, polygon, sector, Disk.point, Disk.forward, w, z, add_zero, sub_zero, k]
    simp [Disk.side]
  rw [a, disk_polygon, endProj]
  have e : position i 0 = (bit i : ℝ) := by cases i <;> simp [position, bit]
  change proj (position i 0, (1 - Disk.side b (u : ℝ)) / 2) =
    proj ((bit i : ℝ), (t : ℝ))
  rw [e, k]
  simp

private theorem stretch_bar {y : ℝ} (a : |y| ≤ 1) :
    stretch (-(1 / 2 - 1 / 2 * (|y| / 2))) 0 (1 / 2 * y) = y := by
  suffices h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      stretch (-(1 / 2 - 1 / 2 * (u / 2))) 0 (1 / 2 * u) = u by
    rcases le_total 0 y with t | t
    · rw [abs_of_nonneg t] at *
      exact h _ t a
    rw [abs_of_nonpos t] at *
    have e := h _ (neg_nonneg.mpr t) a
    rw [mul_neg, stretch_neg] at e
    exact neg_injective e
  intro u l r
  have k : 0 ≤ 1 / 2 - 1 / 2 * (u / 2) := by linarith
  rw [stretch_pos (by rw [width, abs_neg, abs_of_nonneg k, abs_zero]; linarith)
    (by positivity)]
  simp only [liftRay, width, abs_neg, abs_of_nonneg k, abs_zero, min_def]
  grind

attribute [local irreducible] Ball.pt wedge

theorem bar_position (t : I) :
    pt half (Three.vertical false t) = slice quarter (bar t) := by
  rw [← disk_bar, ← wedge_point]
  change wedge _ = wedge (straighten.symm _)
  apply congrArg wedge
  apply straighten.eq_symm_apply.mpr
  rw [straighten_apply]
  apply Subtype.ext
  have b : |1 - 2 * (t : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [t.prop.2], by linarith [t.prop.1]⟩
  simp only [expand, wedgePoint, contract, coord, bar, half, quarter, sign,
    Bool.false_eq_true, ite_false, norm, abs_zero, mul_zero, add_zero, neg_one_mul,
    stretch_bar b, Prod.mk.injEq, and_true]
  ring

end Jones.Arborescent.Pillow.Geometry.SumBall
