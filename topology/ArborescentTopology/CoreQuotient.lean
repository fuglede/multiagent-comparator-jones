import ArborescentTopology.Relevel
import ArborescentTopology.ShrinkLimit
import ArborescentTopology.LongArc

/-!
# Collapsing the inner ball of an arc with radial ends
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

variable {c : I}

def ramp (a : c < 1) (t : I) : I :=
  ⟨max 0 (((t : ℝ) - c) / (1 - (c : ℝ))), le_max_left _ _,
    max_le zero_le_one ((div_le_one (sub_pos.mpr (show (c : ℝ) < 1 from a))).mpr
      (by linarith [t.prop.2]))⟩

theorem ramp_continuous (a : c < 1) : Continuous (ramp a) := by
  apply Continuous.subtype_mk
  fun_prop

theorem ramp_eq (a : c < 1) (t : I) : ramp a t = 0 ↔ t ≤ c := by
  have p := sub_pos.mpr (show (c : ℝ) < 1 from a)
  change ramp a t = 0 ↔ (t : ℝ) ≤ c
  rw [Subtype.ext_iff]
  change max (0 : ℝ) _ = 0 ↔ _
  rw [max_eq_left_iff, div_le_iff₀ p, zero_mul, sub_nonpos]

theorem ramp_zero (a : c < 1) : ramp a 0 = 0 := (ramp_eq a _).mpr c.prop.1

theorem ramp_one (a : c < 1) : ramp a 1 = 1 := by
  have p := sub_pos.mpr (show (c : ℝ) < 1 from a)
  exact Subtype.ext (by norm_num [ramp, div_self p.ne'])

theorem ramp_inj (a : c < 1) {s t : I} (b : ramp a s = ramp a t) (h : ramp a s ≠ 0) :
    s = t := by
  have p := sub_pos.mpr (show (c : ℝ) < 1 from a)
  have f (r : I) (k : ramp a r ≠ 0) :
      (ramp a r : ℝ) = ((r : ℝ) - c) / (1 - (c : ℝ)) := by
    have d := lt_of_not_ge (mt (ramp_eq a r).mpr k)
    exact max_eq_right (div_nonneg (sub_nonneg.mpr (show (c : ℝ) ≤ r from d.le)) p.le)
  have e := congrArg Subtype.val b
  rw [f s h, f t (b ▸ h)] at e
  exact Subtype.ext (sub_left_inj.mp ((div_left_inj₀ p.ne').mp e))

def crush (a : c < 1) := relevel (ramp a)

attribute [local irreducible] Ball.pt

theorem crush_pt (a : c < 1) (s : I) (p : Boundary) :
    crush a (pt s p) = pt (ramp a s) p := relevel_pt (ramp_zero a) _ _

theorem crush_core (a : c < 1) {w : Ball} (h : w ∈ inner c) (x : Ball) :
    crush a x = crush a w ↔ x ∈ inner c := by
  obtain ⟨⟨t, p⟩, rfl⟩ := pt_onto x
  obtain ⟨⟨r, q⟩, rfl⟩ := pt_onto w
  change level (pt r q) ≤ c at h
  rw [level_pt] at h
  change _ ↔ level (pt t p) ≤ c
  rw [crush_pt, crush_pt, (ramp_eq _ _).mpr h, level_pt, pt_eq, ramp_eq]
  exact ⟨fun h => h.1, fun l => ⟨l, Or.inl l⟩⟩

theorem crush_unique (a : c < 1) {w : Ball} (h : w ∈ inner c) (x y : Ball)
    (e : crush a x = crush a y) (k : crush a x ≠ crush a w) : x = y := by
  obtain ⟨⟨t, p⟩, rfl⟩ := pt_onto x
  obtain ⟨⟨r, q⟩, rfl⟩ := pt_onto y
  have n : ramp a t ≠ 0 := fun l => k ((crush_core a h _).mpr
    (show level (pt t p) ≤ c by rw [level_pt]; exact (ramp_eq a t).mp l))
  rw [crush_pt, crush_pt, pt_eq, or_iff_right n] at e
  exact congrArg₂ pt (ramp_inj a e.1 n) e.2

theorem crush_arc (a : c < 1) {A : Set Ball} {w : Ball} (h : w ∈ inner c) (m : w ∈ A)
    (k : ∀ t : I, c < t → ∀ p, pt t p ∈ A ↔ p ∈ poles) : crush a '' A = rays := by
  have z (x : Ball) (u : x ∈ inner c) (p : Boundary) : crush a x = pt 0 p :=
    ((crush_core a (w := pt 0 p) (by change level _ ≤ c; rw [level_pt]; exact c.prop.1) _).mpr
      u).trans (by rw [crush_pt, ramp_zero])
  ext x
  constructor
  · rintro ⟨y, b, rfl⟩
    obtain ⟨⟨t, p⟩, rfl⟩ := pt_onto y
    rcases le_or_gt t c with l | l
    · exact ⟨false, 0, (z _ (by change level (pt t p) ≤ c; rwa [level_pt]) _).symm⟩
    obtain ⟨i, rfl⟩ := (k t l p).mp b
    exact ⟨i, ramp a t, (crush_pt ..).symm⟩
  rintro ⟨i, t, rfl⟩
  by_cases e : t = 0
  · subst t
    exact ⟨w, m, z _ h _⟩
  obtain ⟨s, rfl⟩ := interval_surjective _ (ramp_continuous a) (ramp_zero a) (ramp_one a) t
  exact ⟨_, (k s (lt_of_not_ge (mt (ramp_eq a s).mpr e)) _).mpr ⟨i, rfl⟩, crush_pt ..⟩

end Jones.Arborescent.Pillow.Geometry.SumBall
