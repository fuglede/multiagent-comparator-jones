import ArborescentTopology.Recenter

/-!
# A boundary-fixing homeomorphism of the half cap to a radial arc
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

def rays : Set Ball := {x | ∃ b r, pt r (mark (false, b)) = x}

private theorem side_abs (b : Bool) (r : I) : |(r : ℝ) * Disk.side b 1| = (r : ℝ) := by
  cases b <;> simp [Disk.side, abs_of_nonneg r.prop.1]

attribute [local irreducible] Ball.pt wedge

theorem bend_leg (b : Bool) (r : I) (h : half ≤ r) :
    bendMap (pt r (mark (false, b))) = pt r (mark (false, b)) := by
  rw [← disk_mark, bend_wedge, ← wedge_point]
  apply congrArg wedge
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change (1 : ℝ) / 2 ≤ r at h
  simp only [pushBar, recenter, wedgePoint, contract, endpoint, side_abs]
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

theorem bend_bar (b : Bool) (r t : I) (h : r ≤ half)
    (k : 1 / 2 * (1 - 2 * (t : ℝ)) = r * Disk.side b 1) :
    bendMap (pt half (Three.vertical false t)) = pt r (mark (false, b)) := by
  rw [← disk_bar, ← disk_mark, bend_wedge, ← wedge_point]
  apply congrArg wedge
  apply Subtype.ext
  change (r : ℝ) ≤ 1 / 2 at h
  have p := r.prop.1
  have y : |1 - 2 * (t : ℝ)| = 2 * (r : ℝ) := by
    have e := congrArg abs k
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), side_abs] at e
    linarith
  simp only [pushBar, wedgePoint, contract, recenter, room, bar, half,
    endpoint, norm, abs_zero, mul_zero, k, side_abs, y, sign, Bool.false_eq_true, ite_false,
    Prod.mk.injEq, min_def, max_def]
  grind

theorem physical_rays : bendMap '' physical false = rays := by
  ext x
  constructor
  · rintro ⟨_, (⟨t, rfl⟩ | ⟨r, hr, b, rfl⟩), rfl⟩
    · rcases le_total (2 * (t : ℝ)) 1 with h | h
      · let r : I := ⟨1/2 - (t : ℝ), by constructor <;> linarith [t.prop.1]⟩
        have a : r ≤ half := show 1/2 - (t : ℝ) ≤ 1/2 by linarith [t.prop.1]
        exact ⟨false, r, (bend_bar false r t a (by simp [Disk.side, r]; ring)).symm⟩
      let r : I := ⟨(t : ℝ) - 1/2, by constructor <;> linarith [t.prop.2]⟩
      have a : r ≤ half := show (t : ℝ) - 1/2 ≤ 1/2 by linarith [t.prop.2]
      exact ⟨true, r, (bend_bar true r t a (by simp [Disk.side, r]; ring)).symm⟩
    exact ⟨b, r, (bend_leg b r hr).symm⟩
  rintro ⟨b, r, rfl⟩
  rcases le_total half r with a | a
  · exact ⟨_, Or.inr ⟨r, a, b, rfl⟩, bend_leg b r a⟩
  have h : (r : ℝ) ≤ 1/2 := a
  let t : I := ⟨1/2 - (r : ℝ) * Disk.side b 1, by
    cases b <;> simp only [Disk.side, Bool.false_eq_true, ite_true, ite_false] <;>
      constructor <;> linarith [r.prop.1]⟩
  exact ⟨_, Or.inl ⟨t, rfl⟩, bend_bar b r t a (by dsimp [t]; ring)⟩

theorem cap_resize : Relative (cap quarter) (cap half) := by
  have z : resize 0 = 0 := (warp_end 0).symm.trans (warp_zero 1)
  have o : resize 1 = 1 := (warp_end 1).symm.trans (warp_one 1)
  have e : resize quarter = half := Subtype.ext (by norm_num [resize, quarter, half])
  have k : Continuous resize := by
    apply Continuous.subtype_mk
    fun_prop
  obtain ⟨H, f, u⟩ := retime resize k resize_strict.injective z o
  apply Relative.of_fixed H f
  ext x
  constructor
  · rintro ⟨_, (⟨t, rfl⟩ | ⟨s, h, b, rfl⟩), rfl⟩
    · exact Or.inl ⟨t, by rw [u, e]⟩
    exact Or.inr ⟨resize s, (resize_strict.monotone h).trans e.le, b, (u ..).symm⟩
  rintro (⟨t, rfl⟩ | ⟨s, h, b, rfl⟩)
  · exact ⟨_, Or.inl ⟨t, rfl⟩, by rw [u, e]⟩
  obtain ⟨v, rfl⟩ := interval_surjective resize k z o s
  exact ⟨_, Or.inr ⟨v, resize_strict.le_iff_le.mp (h.trans e.ge), b, rfl⟩, u ..⟩

theorem cap_rays : Relative (cap half) rays := by
  refine cap_resize.symm.trans (Relative.of_fixed bendMap bend_fixed ?_)
  rw [← physical_cap, physical_rays]

end Jones.Arborescent.Pillow.Geometry.SumBall
