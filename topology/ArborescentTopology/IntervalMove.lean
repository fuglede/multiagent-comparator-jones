import ArborescentTopology.CompactMotion

/-!
# Increasing interval maps with controlled support
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Collapse

open Topology Metric

open unitInterval

structure Change where
  map : I → I
  continuous : Continuous map
  strict : StrictMono map
  zero : map 0 = 0
  one : map 1 = 1

namespace Change

theorem onto (f : Change) : Function.Surjective f.map :=
  interval_surjective _ f.continuous f.zero f.one

theorem is_zero (f : Change) (t : I) : f.map t = 0 ↔ t = 0 := by
  conv_lhs => rhs; rw [← f.zero]
  exact f.strict.injective.eq_iff

theorem is_one (f : Change) (t : I) : f.map t = 1 ↔ t = 1 := by
  conv_lhs => rhs; rw [← f.one]
  exact f.strict.injective.eq_iff

/-- Increase the radius v to w, leaving the interval [0,c] untouched. -/
theorem expand {c v w : I} (a : c < v) (b : v ≤ w) (d : w < 1) :
    ∃ f : Change, f.map v = w ∧ ∀ t, t ≤ c → f.map t = t := by
  have p := sub_pos.mpr (show (c : ℝ) < v from a)
  have q := sub_pos.mpr (show (v : ℝ) < 1 from b.trans_lt d)
  let m := ((w : ℝ) - c) / (v - (c : ℝ))
  let n := (1 - (w : ℝ)) / (1 - (v : ℝ))
  have hm : 1 ≤ m := (one_le_div p).mpr (sub_le_sub (show (v : ℝ) ≤ w from b) le_rfl)
  have hn : 0 < n := div_pos (sub_pos.mpr (show (w : ℝ) < 1 from d)) q
  let g (t : ℝ) := max t (min (c + m * (t - c)) (1 - n * (1 - t)))
  have u (t : ℝ) (h : t ≤ c) : g t = t :=
    max_eq_left ((min_le_left _ _).trans (by nlinarith))
  have j : g 1 = 1 := max_eq_left ((min_le_right _ _).trans (by simp))
  have k : g v = (w : ℝ) := by
    have e : (v : ℝ) ≤ w := b
    dsimp [g, m, n]
    rw [div_mul_cancel₀ _ p.ne', div_mul_cancel₀ _ q.ne']
    simp [e]
  have s : StrictMono g := by
    intro x y h
    have l : (c : ℝ) + m * (x - c) < c + m * (y - c) := by nlinarith
    have r : 1 - n * (1 - x) < 1 - n * (1 - y) := by nlinarith
    simp only [g, max_def, min_def]
    grind
  let f (t : I) : I := ⟨g t, (u 0 c.prop.1).ge.trans (s.monotone t.prop.1),
    (s.monotone t.prop.2).trans j.le⟩
  have h : Continuous f := by
    apply Continuous.subtype_mk
    unfold g
    fun_prop
  exact ⟨⟨f, h, fun _ _ ht => s ht, Subtype.ext (u 0 c.prop.1), Subtype.ext j⟩,
    Subtype.ext k, fun t ht => Subtype.ext (u t ht)⟩

/-- Compress an initial interval into a smaller one and fix a neighborhood of one. -/
theorem compress {v w : I} (a : 0 < v) (b : w < 1) :
    ∃ (f : Change) (u : I), u < 1 ∧ f.map w ≤ v ∧ ∀ t, u ≤ t → f.map t = t := by
  obtain ⟨u, h, m⟩ := exists_between b
  have h0 : σ u < σ w := by
    change ((σ u : I) : ℝ) < σ w
    rw [coe_symm_eq, coe_symm_eq]
    exact sub_lt_sub_left (show (w : ℝ) < u from h) _
  by_cases e : w ≤ v
  · exact ⟨⟨id, continuous_id, strictMono_id, rfl, rfl⟩, u, m, e, fun _ _ => rfl⟩
  have h1 : σ w ≤ σ v := by
    change ((σ w : I) : ℝ) ≤ σ v
    rw [coe_symm_eq, coe_symm_eq]
    exact sub_le_sub le_rfl (show (v : ℝ) ≤ w from (lt_of_not_ge e).le)
  have h2 : σ v < 1 := by
    change ((σ v : I) : ℝ) < 1
    rw [coe_symm_eq]
    linarith [show (0 : ℝ) < v from a]
  obtain ⟨f, k, l⟩ := expand h0 h1 h2
  have c : Continuous (fun t => σ (f.map (σ t))) :=
    continuous_symm.comp (f.continuous.comp continuous_symm)
  have j : StrictMono (fun t => σ (f.map (σ t))) := by
    intro x y hxy
    exact symm_lt_symm.mpr (f.strict (symm_lt_symm.mpr hxy))
  refine ⟨⟨_, c, j, by simp [f.one], by simp [f.zero]⟩, u, m, ?_, ?_⟩
  · change σ (f.map (σ w)) ≤ v
    rw [k, symm_symm]
  intro t ht
  change σ (f.map (σ t)) = t
  rw [l _ (symm_le_symm.mpr ht), symm_symm]

end Change

end Jones.Arborescent.Pillow.Geometry.Collapse
