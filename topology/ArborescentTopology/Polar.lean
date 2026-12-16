import ArborescentTopology.Rays

/-!
# Polar coordinates on the full diamond

Continue the annulus on straight rays from its inner boundary. These
coordinates have exactly the fibres of the cone on the period-two
circle, with all angles identified at radius zero and nowhere else.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Patch

open Topology unitInterval

def factor (r : I) : I := ⟨min (2 * (r : ℝ)) 1,
  le_min (by linarith [r.prop.1]) zero_le_one, min_le_right _ _⟩

def polar (r : I) (a : Angle) : Diamond :=
  contract (factor r) (ringAt (max r half) a)

theorem polar_continuous : Continuous (fun z : I × Angle => polar z.1 z.2) := by
  have f : Continuous factor := by
    apply Continuous.subtype_mk
    fun_prop
  exact contract_continuous.comp ((f.comp continuous_fst).prodMk
    (ring_continuous.comp ((continuous_fst.max continuous_const).prodMk continuous_snd)))

theorem polar_outer {r : I} (h : half ≤ r) (a : Angle) :
    polar r a = ringAt r a := by
  change (1 / 2 : ℝ) ≤ r at h
  have e : factor r = 1 := Subtype.ext (min_eq_right (by linarith : 1 ≤ 2 * (r : ℝ)))
  rw [polar, e, contract_one, max_eq_left (show half ≤ r from h)]

theorem polar_inner {r : I} (h : r ≤ half) (a : Angle) :
    polar r a = contract (factor r) (ringAt half a) := by
  rw [polar, max_eq_right h]

theorem factor_inner {r : I} (h : r ≤ half) : (factor r : ℝ) = 2 * r := by
  change (r : ℝ) ≤ 1 / 2 at h
  exact min_eq_left (by linarith)

theorem polar_size {r : I} (h : r ≤ half) (a : Angle) :
    size (polar r a) = (r : ℝ) := by
  rw [polar_inner h, contract_size, factor_inner h, (ring_size_eq half a).mpr rfl]
  ring

theorem polar_small (r : I) (a : Angle) :
    size (polar r a) ≤ 1 / 2 ↔ r ≤ half := by
  rcases le_total r half with h | h
  · rw [polar_size h]; rfl
  · rw [polar_outer h, ring_size_le]

theorem polar_zero (a : Angle) : (polar 0 a).val = (0, 0) :=
  size_zero (polar_size (r := 0) (by exact bot_le) a)

theorem polar_eq {r s : I} {a b : Angle} :
    polar r a = polar s b ↔ r = s ∧ (r = 0 ∨ a = b) := by
  constructor
  · intro e
    by_cases h : r ≤ half
    · have h' := (polar_small s b).mp (by rw [← e]; exact (polar_small r a).mpr h)
      have u : r = s := Subtype.ext (by rw [← polar_size h a, e, polar_size h' b])
      subst s
      refine ⟨rfl, ?_⟩
      by_cases k : r = 0
      · exact Or.inl k
      have n : (factor r : ℝ) ≠ 0 := by
        rw [factor_inner h]
        exact mul_ne_zero (by norm_num) (unitInterval.coe_ne_zero.mpr k)
      rw [polar_inner h, polar_inner h] at e
      rcases (ring_eq.mp (contract_injective n e)).2 with j | j
      · exact Or.inr j
      · norm_num [half] at j
    · have h' : ¬ s ≤ half := by rw [← polar_small s b, ← e, polar_small]; exact h
      rw [polar_outer (not_le.mp h).le, polar_outer (not_le.mp h').le, ring_eq] at e
      refine ⟨e.1, ?_⟩
      rcases e.2 with j | j
      · exact Or.inr j
      · exact Or.inl (Subtype.ext j.1)
  · rintro ⟨rfl, rfl | rfl⟩
    · exact Subtype.ext ((polar_zero a).trans (polar_zero b).symm)
    · rfl

theorem polar_onto : Function.Surjective (fun z : I × Angle => polar z.1 z.2) := by
  intro p
  by_cases h : size p ≤ 1 / 2
  · rcases (size_nonneg p).eq_or_lt with e | e
    · exact ⟨(0, 0), Subtype.ext ((polar_zero 0).trans (size_zero e.symm).symm)⟩
    obtain ⟨q, hq, k⟩ := ray e h
    obtain ⟨s, a, rfl⟩ := ring_onto q
    obtain rfl := (ring_size_eq _ _).mp hq
    let r : I := ⟨size p, e.le, by linarith⟩
    have d : r ≤ half := h
    refine ⟨(r, a), ?_⟩
    change polar r a = p
    rw [polar_inner d, show factor r = ⟨2 * size p, by constructor <;> linarith⟩ from
      Subtype.ext (factor_inner d)]
    exact k
  · obtain ⟨r, a, rfl⟩ := ring_onto p
    exact ⟨(r, a), polar_outer (not_le.mp (mt (ring_size_le r a).mpr h)).le _⟩

theorem polar_quotient : IsQuotientMap (fun z : I × Angle => polar z.1 z.2) := by
  let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  exact .of_surjective_continuous polar_onto polar_continuous

theorem polar_opposite (r : I) (a : Angle) :
    polar r (a + phase 1) = turn (polar r a) := by
  rw [polar, polar, ring_opposite]
  exact Subtype.ext (by simp [turn, contract, neg])

end Jones.Arborescent.Pillow.Geometry.Patch
