import ArborescentTopology.Spokes
import ArborescentTopology.CoreShrink

/-!
# Compactifying the open ball at a single point
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Topology unitInterval Collapse

open Ball SumBall

def spanRadius {c : I} (a : c < 1) : Change where
  map t := ⟨((t : ℝ) + (ramp a t : ℝ))/2, by
    constructor <;> linarith [t.prop.1, t.prop.2, (ramp a t).prop.1, (ramp a t).prop.2]⟩
  continuous := by
    apply Continuous.subtype_mk
    have := ramp_continuous a
    fun_prop
  strict := by
    intro s t g
    have p := sub_pos.mpr (show (c : ℝ) < 1 from a)
    have m : (ramp a s : ℝ) ≤ ramp a t := max_le_max le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub (show (s : ℝ) ≤ t from g.le) le_rfl) p.le)
    exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le (show (s : ℝ) < t from g) m)
      (by norm_num : (0 : ℝ) < 2)
  zero := Subtype.ext (by simp [ramp_zero])
  one := Subtype.ext (by norm_num [ramp_one])

theorem span_inner {c : I} (a : c < 1) {r : I} (h : r ≤ c) :
    2 * ((spanRadius a).map r : ℝ) = r := by
  simp [spanRadius, (ramp_eq a _).mpr h]
  ring

private def pick := Function.surjInv pt_onto

def compactify (f : Change) (x : Ball) : Model :=
  spoke (f.map (pick x).1) (pick x).2

attribute [local irreducible] Ball.pt spoke

theorem compactify_pt (f : Change) (t : I) (p : Boundary) :
    compactify f (pt t p) = spoke (f.map t) p := by
  have b := pt_eq.mp (show pt (pick (pt t p)).1 (pick (pt t p)).2 = pt t p
    from Function.rightInverse_surjInv pt_onto _)
  rw [compactify, spoke_eq]
  exact ⟨congrArg f.map b.1, b.2.imp (fun k => (f.is_zero _).mpr k) Or.inr⟩

theorem compactify_continuous (f : Change) : Continuous (compactify f) := by
  apply pt_quotient.continuous_iff.mpr
  simp only [Function.comp_def, compactify_pt]
  exact spoke_continuous.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)

theorem compactify_onto (f : Change) : Function.Surjective (compactify f) := by
  intro x
  obtain ⟨⟨s, p⟩, rfl⟩ := spoke_onto x
  obtain ⟨t, rfl⟩ := f.onto s
  exact ⟨pt t p, compactify_pt f t p⟩

theorem compactify_north (f : Change) (x : Ball) :
    compactify f x = north ↔ level x = 1 := by
  obtain ⟨⟨t, p⟩, rfl⟩ := pt_onto x
  rw [compactify_pt, ← latitude_north, latitude_spoke, f.is_one, level_pt]

theorem compactify_inj (f : Change) {x y : Ball}
    (h : compactify f x = compactify f y) (m : level x ≠ 1) : x = y := by
  obtain ⟨⟨t, p⟩, rfl⟩ := pt_onto x
  obtain ⟨⟨s, q⟩, rfl⟩ := pt_onto y
  rw [level_pt] at m
  rw [compactify_pt, compactify_pt, spoke_eq, f.is_zero, f.is_one, or_iff_right m,
    f.strict.injective.eq_iff] at h
  exact pt_eq.mpr h

end Jones.Arborescent.Pillow.Geometry.Three
