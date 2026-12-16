import ArborescentTopology.Wedge

/-!
# A change of coordinates straightening the horizontal tangle

At fixed axial coordinate x and height z, stretch the positive and
negative halves of the remaining interval by a symmetric piecewise
linear map. It fixes the two endpoints and commutes with reflection.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

def width (x z : ℝ) := 2 * (1 - |x| - |z|)

def liftRay (x z y : ℝ) := min (2 * y) (min (y + 2 * |x|) ((width x z + y) / 2))

def stretch (x z y : ℝ) := liftRay x z (max y 0) - liftRay x z (max (-y) 0)

theorem stretch_cont : Continuous (fun p : ℝ × Plane => stretch p.1 p.2.2 p.2.1) := by
  unfold stretch liftRay width
  fun_prop

theorem stretch_neg (x z y : ℝ) : stretch x z (-y) = -stretch x z y := by
  simp [stretch]

theorem stretch_pos {x z y : ℝ} (h : 0 ≤ width x z) (a : 0 ≤ y) :
    stretch x z y = liftRay x z y := by
  have b : liftRay x z 0 = 0 := by
    simp only [liftRay, mul_zero, min_eq_left (le_min
      (show (0 : ℝ) ≤ 0 + 2 * |x| by positivity)
      (show (0 : ℝ) ≤ (width x z + 0) / 2 by linarith))]
  rw [stretch, max_eq_left a, max_eq_right (neg_nonpos.mpr a), b, sub_zero]

theorem stretch_strict (x z : ℝ) : StrictMono (stretch x z) := by
  have a : StrictMono (liftRay x z) := by
    intro u v h
    simp only [liftRay, min_def]
    grind
  intro u v h
  by_cases k : 0 < v
  · have l : max u 0 < max v 0 := by rw [max_eq_left k.le]; exact max_lt h k
    unfold stretch
    linarith [a l, a.monotone (max_le_max (neg_le_neg h.le) (le_refl 0))]
  have l : max (-v) 0 < max (-u) 0 := by
    rw [max_eq_left (show 0 ≤ -u by linarith)]
    exact max_lt (neg_lt_neg h) (by linarith)
  unfold stretch
  linarith [a.monotone (max_le_max h.le (le_refl 0)), a l]

theorem stretch_boundary {x z y : ℝ} (h : |y| = width x z) : stretch x z y = y := by
  have b : stretch x z (width x z) = width x z := by
    have k : 0 ≤ width x z := h ▸ abs_nonneg y
    rw [stretch_pos k k]
    simp only [liftRay, min_def]
    grind [abs_nonneg x]
  rcases le_total 0 y with t | t
  · rw [abs_of_nonneg t] at h
    exact h.symm ▸ b
  rw [abs_of_nonpos t] at h
  rw [← h, stretch_neg] at b
  linarith

theorem wedge_iff (x y z : ℝ) :
    |x| + norm (y, z) ≤ 1 ↔ |y| ≤ width x z := by
  simp only [norm, width]
  constructor <;> intro k <;> linarith

theorem stretch_iff (x y z : ℝ) : |stretch x z y| ≤ width x z ↔ |y| ≤ width x z := by
  by_cases h : 0 ≤ width x z
  · have p : stretch x z (width x z) = width x z := stretch_boundary (abs_of_nonneg h)
    have q : stretch x z (-width x z) = -width x z := by rw [stretch_neg, p]
    have k := stretch_strict x z
    rw [abs_le, abs_le, ← k.le_iff_le (a := -width x z) (b := y),
      ← k.le_iff_le (a := y) (b := width x z), p, q]
  exact iff_of_false (by linarith [abs_nonneg (stretch x z y)]) (by linarith [abs_nonneg y])

def expand (p : Wedge) : Wedge :=
  ⟨(p.val.1, stretch p.val.1 p.val.2.2 p.val.2.1, p.val.2.2),
    (wedge_iff ..).mpr ((stretch_iff ..).mpr ((wedge_iff ..).mp p.prop))⟩

theorem expand_continuous : Continuous expand := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.fst.prodMk
    ((stretch_cont.comp continuous_subtype_val).prodMk continuous_subtype_val.snd.snd))

theorem expand_bijective : Function.Bijective expand := by
  constructor
  · rintro ⟨⟨x, y, z⟩, h⟩ ⟨⟨r, s, t⟩, k⟩ p
    simp only [expand, Subtype.ext_iff, Prod.mk.injEq] at p
    obtain ⟨rfl, e, rfl⟩ := p
    exact Subtype.ext (Prod.ext rfl (Prod.ext ((stretch_strict x z).injective e) rfl))
  rintro ⟨⟨x, y, z⟩, h⟩
  have b := (wedge_iff x y z).mp h
  have l := (abs_nonneg y).trans b
  have c : Continuous (stretch x z) := by unfold stretch liftRay; fun_prop
  obtain ⟨v, e⟩ := intermediate_value_univ (-width x z) (width x z) c
    (show y ∈ Set.Icc _ _ by
      rw [stretch_neg, stretch_boundary (abs_of_nonneg l)]
      exact abs_le.mp b)
  have k := (stretch_iff x v z).mp (e.symm ▸ b)
  exact ⟨⟨(x, v, z), (wedge_iff ..).mpr k⟩, Subtype.ext (Prod.ext rfl (Prod.ext e rfl))⟩

instance : CompactSpace Wedge := wedge.symm.surjective.compactSpace wedge.symm.continuous

def straighten : Wedge ≃ₜ Wedge :=
  (Equiv.ofBijective expand expand_bijective).toHomeomorphOfContinuousClosed
    expand_continuous expand_continuous.isClosedMap

theorem straighten_apply (p : Wedge) : straighten p = expand p := rfl

theorem straighten_end (i : Bool) (d : Diamond) :
    straighten (wedgePoint (i, 1, d)) = wedgePoint (i, 1, d) := by
  let p := wedgePoint (i, 1, d)
  have k : |p.val.1| + norm p.val.2 = 1 := by
    have a := sub_nonneg.mpr (norm_bounds d).2
    cases i <;> simp [p, wedgePoint, sign, contract_one, abs_of_nonneg a]
    rw [abs_of_nonpos (sub_nonpos.mpr (norm_bounds d).2)]
    ring
  have a : |p.val.2.1| = width p.val.1 p.val.2.2 := by
    unfold norm at k
    unfold width
    linarith
  exact Subtype.ext (Prod.ext rfl (Prod.ext (stretch_boundary a) rfl))

def flip (z : Wedge) : Wedge := ⟨(-z.val.1, z.val.2), by simpa using z.prop⟩

theorem straighten_flip (p : Wedge) : straighten (flip p) = flip (straighten p) :=
  Subtype.ext (by simp [straighten_apply, flip, expand, stretch, liftRay, width])

end Jones.Arborescent.Pillow.Geometry.SumBall
