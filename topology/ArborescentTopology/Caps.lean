import ArborescentTopology.CapChart
import ArborescentTopology.Neutral

/-!
# The vertical tangle cuts into a pair of opposed caps
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

/-- A rectangular cap based on the left end disk. -/
def cap (c : I) : Set Ball :=
  {x | (∃ t, slice c (bar t) = x) ∨ ∃ s, s ≤ c ∧ ∃ b, slice s (endpoint b) = x}

def physical (i : Bool) : Set Ball :=
  {x | (∃ t, pt half (Three.vertical i t) = x) ∨
    ∃ r, half ≤ r ∧ ∃ b, pt r (mark (i, b)) = x}

abbrev mirror := coneMap reflect

attribute [local irreducible] Ball.pt slice embed

theorem physical_cap : physical false = cap quarter := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨r, hr, b, rfl⟩)
    · exact Or.inl ⟨t, (bar_position t).symm⟩
    let s : I := ⟨(1 - (r : ℝ))/2, by constructor <;> linarith [r.prop.1, r.prop.2]⟩
    change (1 : ℝ) / 2 ≤ r at hr
    exact Or.inr ⟨s, show (1 - (r : ℝ)) / 2 ≤ 1 / 4 by linarith, b,
      (radial false b r s hr (by simp [s, sign]; ring)).symm⟩
  rintro (⟨t, rfl⟩ | ⟨s, hs, b, rfl⟩)
  · exact Or.inl ⟨t, bar_position t⟩
  change (s : ℝ) ≤ 1 / 4 at hs
  let r : I := ⟨1 - 2 * (s : ℝ), by constructor <;> linarith [s.prop.1]⟩
  have hr : half ≤ r := show (1 : ℝ)/2 ≤ 1 - 2 * (s : ℝ) by linarith
  exact Or.inr ⟨r, hr, b, radial false b r s hr (by simp [r, sign])⟩

theorem physical_mirror (i : Bool) : mirror '' physical i = physical (!i) := by
  have v (t : I) : mirror (pt half (Three.vertical i t)) = pt half (Three.vertical (!i) t) := by
    rw [coneMap_pt, ← disk_bar, reflect_disk, disk_bar]
  have m (r b) : mirror (pt r (mark (i, b))) = pt r (mark (!i, b)) := by
    rw [coneMap_pt, ← disk_mark, reflect_disk, disk_mark]
  ext x
  constructor
  · rintro ⟨_, (⟨t, rfl⟩ | ⟨r, h, b, rfl⟩), rfl⟩
    · exact Or.inl ⟨t, (v t).symm⟩
    exact Or.inr ⟨r, h, b, (m r b).symm⟩
  rintro (⟨t, rfl⟩ | ⟨r, h, b, rfl⟩)
  · exact ⟨_, Or.inl ⟨t, rfl⟩, v t⟩
  exact ⟨_, Or.inr ⟨r, h, b, rfl⟩, m r b⟩

theorem vertical_caps : slope ⟨0, 1⟩ = physical false ∪ physical true := by
  rw [slope, Three.vertical_lines]
  ext x
  constructor
  · rintro (⟨_, ⟨i, t, rfl⟩, rfl⟩ | ⟨r, h, p, a, rfl⟩)
    · cases i
      · exact Or.inl (Or.inl ⟨t, rfl⟩)
      exact Or.inr (Or.inl ⟨t, rfl⟩)
    obtain ⟨⟨i, b⟩, rfl⟩ := (marked_iff _).mp a
    cases i
    · exact Or.inl (Or.inr ⟨r, h, b, rfl⟩)
    exact Or.inr (Or.inr ⟨r, h, b, rfl⟩)
  rintro ((⟨t, rfl⟩ | ⟨r, h, b, rfl⟩) | (⟨t, rfl⟩ | ⟨r, h, b, rfl⟩))
  · exact Or.inl ⟨_, ⟨false, t, rfl⟩, rfl⟩
  · exact Or.inr ⟨r, h, _, (marked_iff _).mpr ⟨_, rfl⟩, rfl⟩
  · exact Or.inl ⟨_, ⟨true, t, rfl⟩, rfl⟩
  · exact Or.inr ⟨r, h, _, (marked_iff _).mpr ⟨_, rfl⟩, rfl⟩

theorem embed_mirror (x : Ball) : embed true (mirror x) = mirror (embed false x) := by
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  rw [reflect_slice, embed_slice, embed_slice, reflect_slice]
  have a : scale true (σ s) = σ (scale false s) := by
    apply Subtype.ext
    simp [scale, bit, coe_symm_eq]
    ring
  rw [a]

theorem embed_cap : embed false '' cap half = cap quarter := by
  have e : scale false half = quarter := Subtype.ext (by norm_num [scale, bit, half, quarter])
  ext x
  constructor
  · rintro ⟨_, (⟨t, rfl⟩ | ⟨s, h, b, rfl⟩), rfl⟩
    · exact Or.inl ⟨t, by rw [embed_slice, e]⟩
    change (s : ℝ) ≤ 1/2 at h
    exact Or.inr ⟨scale false s, show (0 + (s : ℝ)) / 2 ≤ 1 / 4 by linarith, b,
      (embed_slice ..).symm⟩
  rintro (⟨t, rfl⟩ | ⟨s, h, b, rfl⟩)
  · exact ⟨_, Or.inl ⟨t, rfl⟩, by rw [embed_slice, e]⟩
  change (s : ℝ) ≤ 1 / 4 at h
  let v : I := ⟨2 * (s : ℝ), by constructor <;> linarith [s.prop.1]⟩
  have a : scale false v = s := Subtype.ext (by simp [scale, v, bit])
  exact ⟨_, Or.inr ⟨v, show 2 * (s : ℝ) ≤ 1 / 2 by linarith, b, rfl⟩, by rw [embed_slice, a]⟩

theorem vertical_join : slope ⟨0, 1⟩ = join (cap half) (mirror '' cap half) := by
  rw [vertical_caps, join, ← show (!false) = true from rfl, ← physical_mirror,
    physical_cap, ← embed_cap, Set.image_image, Set.image_image]
  simp only [Bool.not_false, embed_mirror]

end Jones.Arborescent.Pillow.Geometry.SumBall
