import ArborescentTopology.CapCone
import ArborescentTopology.Adjust

/-!
# After capping one end the only outer strands are the two opposite radii
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

def poles : Set Boundary := {p | ∃ b, mark (false, b) = p}

def StandardNear (A : Set Ball) (P : Set Boundary) : Prop :=
  ∃ c : I, c < 1 ∧ ∀ t : I, c < t → ∀ p, pt t p ∈ A ↔ p ∈ P

attribute [local irreducible] Ball.pt slice embed

theorem avoids_shell {K : Set Ball} (k : IsClosed K) (m : ∀ p, pt 1 p ∉ K) :
    ∃ c : I, c < 1 ∧ ∀ t : I, c < t → ∀ p, pt t p ∉ K := by
  let L : Set (I × Boundary) := (fun z => pt z.1 z.2) ⁻¹' K
  by_cases a : L.Nonempty
  · have l : IsCompact L := (k.preimage pt_continuous).isCompact
    obtain ⟨⟨c, p⟩, h, z⟩ := l.exists_isMaxOn a continuous_fst.continuousOn
    refine ⟨c, lt_of_le_of_ne (show c ≤ 1 from c.prop.2) ?_, fun t ht q v => ?_⟩
    · rintro rfl
      exact m p h
    exact ht.not_ge (z (show (t,q) ∈ L from v))
  exact ⟨0, zero_lt_one, fun t _ p h => a ⟨(t,p), h⟩⟩

private def short := {z : I × Diamond | z.1 ≤ half ∧ norm z.2.val ≤ 1/2}

private def region := (fun z : I × Diamond => slice (scale true z.1) z.2) '' short

private theorem region_closed : IsClosed region := by
  have a : IsClosed short :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_le (norm_continuous.comp continuous_snd.subtype_val) continuous_const)
  exact (a.isCompact.image (slice_continuous.comp
    (((scale_continuous true).comp continuous_fst).prodMk continuous_snd))).isClosed

private theorem region_interior (p : Boundary) : pt 1 p ∉ region := by
  rintro ⟨⟨s, d⟩, ⟨h, u⟩, k⟩
  have g := (@slice_boundary (scale true s) d).mp ⟨p, k.symm⟩
  change (s : ℝ) ≤ 1/2 at h
  change norm d.val ≤ 1/2 at u
  rcases g with a | a | a
  · have j := congrArg Subtype.val a
    change (1 + (s : ℝ))/2 = 0 at j
    linarith [s.prop.1]
  · have j := congrArg Subtype.val a
    change (1 + (s : ℝ))/2 = 1 at j
    linarith
  linarith

private theorem region_cap {x : Ball} (h : x ∈ cap half) : embed true x ∈ region := by
  rcases h with ⟨t, rfl⟩ | ⟨s, h, b, rfl⟩
  · exact ⟨(half, bar t), ⟨le_rfl, bar_norm _⟩, (embed_slice ..).symm⟩
  exact ⟨(s, endpoint b), ⟨h, (norm_endpoint b).le⟩, (embed_slice ..).symm⟩

theorem left_flat_outer {r : I} (h : half < r) (p : Boundary) :
    pt r p ∈ embed false '' flat ↔ p ∈ poles := by
  constructor
  · rintro ⟨x, a, e⟩
    have j := (embed_flat false x).mpr a
    rw [e] at j
    obtain ⟨⟨i, b⟩, rfl⟩ := (marked_iff _).mp (flat_outer h j)
    cases i
    · exact ⟨b, rfl⟩
    let s : I := ⟨(1 + (r : ℝ))/2, by constructor <;> linarith [r.prop.1, r.prop.2]⟩
    have q := radial true b r s h.le (by simp [s, sign]; ring)
    obtain ⟨⟨u, d⟩, rfl⟩ := slice_onto x
    have g := (slice_eq.mp ((embed_slice ..).symm.trans (e.trans q)))
    obtain ⟨rfl, m | m⟩ := g
    · have l := congrArg Subtype.val m
      change ((0 : ℝ) + u)/2 = (1 + (r : ℝ))/2 at l
      change (1 : ℝ)/2 < r at h
      linarith [u.prop.2]
    · linarith [norm_endpoint b]
  rintro ⟨b, rfl⟩
  let s : I := ⟨1 - (r : ℝ), by constructor <;> linarith [r.prop.1, r.prop.2]⟩
  exact ⟨slice s (endpoint b), (flat_iff ..).mpr ⟨b, rfl⟩,
    (embed_slice ..).trans (radial false b r _ h.le (by simp [s, scale, bit, sign]; ring)).symm⟩

theorem long_ends {A : Set Ball} (a : Collared A) :
    StandardNear (join A (cap half)) poles := by
  obtain ⟨K, k, f, u⟩ := a
  have m (p : Boundary) : pt 1 p ∉ embed false '' K ∪ region := by
    rintro (⟨x, h, e⟩ | h)
    · obtain ⟨q, rfl⟩ := embed_boundary _ _ ⟨p, e.symm⟩
      exact f q h
    exact region_interior p h
  obtain ⟨c, l, w⟩ := avoids_shell
    (((embed_embedding false).continuous.isClosedMap K k).union region_closed) m
  have t : half < 1 := show (1 : ℝ)/2 < 1 by norm_num
  refine ⟨max c half, max_lt l t, ?_⟩
  intro r h p
  obtain ⟨b, d⟩ := max_lt_iff.mp h
  rw [← left_flat_outer d]
  constructor
  · rintro (⟨x, v, e⟩ | ⟨x, v, e⟩)
    · exact ⟨x, (u x (fun y => w r b p (.inl ⟨x, y, e⟩))).mp v, e⟩
    exact False.elim (w r b p (.inr (e ▸ region_cap v)))
  · rintro ⟨x, v, e⟩
    exact Or.inl ⟨x, (u x (fun y => w r b p (.inl ⟨x, y, e⟩))).mpr v, e⟩

end Jones.Arborescent.Pillow.Geometry.SumBall
