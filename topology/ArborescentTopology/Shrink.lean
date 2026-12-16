import ArborescentTopology.Relative
import ArborescentTopology.CompactMotion

/-!
# Coordinates for the Alexander trick
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ball

open Topology unitInterval

def shrink (t : I) (x : Ball) : Ball :=
  ⟨times t x.val, by
    rw [squares_times]
    have a : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.prop.1, t.prop.2]
    exact (mul_le_of_le_one_right (sq_nonneg _) x.prop).trans a⟩

theorem shrink_continuous : Continuous (fun z : I × Ball => shrink z.1 z.2) := by
  apply Continuous.subtype_mk
  unfold times
  fun_prop

theorem shrink_pt (t r : I) (p : Boundary) : shrink t (pt r p) = pt (t * r) p := by
  apply Subtype.ext
  change times t (times r _) = times ((t : ℝ) * r) _
  simp [times, mul_assoc]

theorem shrink_one (x : Ball) : shrink 1 x = x := Subtype.ext (by simp [shrink, times])

theorem shrink_eq (t : I) (x y : Ball) :
    shrink t x = shrink t y ↔ t = 0 ∨ x = y := by
  constructor
  · intro h
    by_cases k : t = 0
    · exact Or.inl k
    have n := unitInterval.coe_ne_zero.mpr k
    have e := congrArg Subtype.val h
    simp only [shrink, times, Prod.mk.injEq] at e
    exact Or.inr (Subtype.ext (Prod.ext (Prod.ext
      (mul_left_cancel₀ n e.1.1) (mul_left_cancel₀ n e.1.2)) (mul_left_cancel₀ n e.2)))
  · rintro (rfl | rfl)
    · exact Subtype.ext (by simp [shrink, times])
    rfl

attribute [local irreducible] pt shrink

theorem shrink_onto (t r : I) (p : Boundary) (h : r ≤ t) :
    ∃ x, shrink t x = pt r p := by
  by_cases z : t = 0
  · have m : r = 0 := le_antisymm (h.trans z.le) r.prop.1
    exact ⟨pt 1 p, by rw [shrink_pt, mul_one, z, m]⟩
  have b := lt_of_le_of_ne t.prop.1 (unitInterval.coe_ne_zero.mpr z).symm
  let s : I := ⟨(r : ℝ) / t, div_nonneg r.prop.1 t.prop.1, (div_le_one b).mpr h⟩
  have l : t * s = r := Subtype.ext (mul_div_cancel₀ _ b.ne')
  exact ⟨pt s p, by rw [shrink_pt, l]⟩

theorem shrink_outer {t r : I} (h : t ≤ r) {x : Ball} {p : Boundary}
    (e : shrink t x = pt r p) : r = t ∧ (t = 0 ∨ x = pt 1 p) := by
  obtain ⟨⟨s, q⟩, rfl⟩ := pt_onto x
  rw [shrink_pt] at e
  have m := (pt_eq.mp e).1
  have l : r ≤ t := m ▸ (show t * s ≤ t from mul_le_of_le_one_right t.prop.1 s.prop.2)
  have k := le_antisymm l h
  rw [k] at e
  exact ⟨k, (shrink_eq ..).mp (by rw [shrink_pt, e, shrink_pt, mul_one])⟩

abbrev Domain := (I × Ball) ⊕ (I × I × Boundary)

def scatter (f : Ball ≃ₜ Ball) : Domain → I × Ball :=
  Sum.elim (fun z => (z.1, shrink z.1 (f z.2)))
    (fun z => (z.1, pt (max z.1 z.2.1) z.2.2))

theorem scatter_quotient (f : Ball ≃ₜ Ball) : IsQuotientMap (scatter f) := by
  apply IsQuotientMap.of_surjective_continuous
  · rintro ⟨t, x⟩
    obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
    rcases le_total t r with h | h
    · exact ⟨.inr (t, r, p), Prod.ext rfl (congrArg (fun s => pt s p) (max_eq_right h))⟩
    obtain ⟨y, k⟩ := shrink_onto t r p h
    obtain ⟨z, rfl⟩ := f.surjective y
    exact ⟨.inl (t, z), Prod.ext rfl k⟩
  · apply continuous_sum_dom.mpr
    constructor
    · exact continuous_fst.prodMk (shrink_continuous.comp
        (continuous_fst.prodMk (f.continuous.comp continuous_snd)))
    exact continuous_fst.prodMk (pt_continuous.comp
      ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd))

end Jones.Arborescent.Pillow.Geometry.Ball
