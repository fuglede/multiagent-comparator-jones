import ArborescentTopology.CoreQuotient

/-!
# Localizing contractions of the proper arc to a thin collar of the core
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball Collapse

/-- A contraction on the interior must be the identity near the Ball.edge,
but the size of that neighborhood can depend on the target. -/
def Contracts (A : Set Ball) (w : Ball) : Prop :=
  ∀ c : I, c < 1 → ∀ W : Set Ball, IsOpen W → w ∈ W →
    ∃ (H : Ball ≃ₜ Ball) (u : I), u < 1 ∧ H w = w ∧
      (∀ x, H x ∈ A ↔ x ∈ A) ∧ (∀ x, u ≤ level x → H x = x) ∧
      ∀ x ∈ inner c, H x ∈ W

variable {A : Set Ball} {w : Ball} {c : I}

theorem stretch_collar (k : ∀ t : I, c < t → ∀ p, pt t p ∈ A ↔ p ∈ poles)
    {v u : I} (a : c < v) (b : v ≤ u) (d : u < 1) :
    ∃ f : Ball ≃ₜ Ball, (∀ x ∈ inner c, f x = x) ∧
      (∀ x, f x ∈ A ↔ x ∈ A) ∧ ∀ x, v ≤ level x → u ≤ level (f x) := by
  obtain ⟨g, e, m⟩ := Change.expand a b d
  obtain ⟨f, h⟩ := radial_change g
  have fixed (x) (l : x ∈ inner c) : f x = x := by
    obtain ⟨⟨t, p⟩, rfl⟩ := pt_onto x
    change level (pt t p) ≤ c at l
    rw [level_pt] at l
    rw [h, m _ l]
  refine ⟨f, fixed, ?_, ?_⟩
  · intro x
    obtain ⟨⟨t, p⟩, rfl⟩ := pt_onto x
    rcases le_or_gt t c with l | l
    · rw [h, m _ l]
    have j : c < g.map t := (m _ le_rfl).ge.trans_lt (g.strict l)
    rw [h, k _ j, k _ l]
  intro x l
  obtain ⟨⟨t, p⟩, rfl⟩ := pt_onto x
  rw [level_pt] at l
  rw [h, level_pt, ← e]
  exact g.strict.monotone l

theorem localized (h : Contracts A w) (a : level w < c) (l : c < 1)
    (k : ∀ t : I, c < t → ∀ p, pt t p ∈ A ↔ p ∈ poles)
    (U W : Set Ball) (o : IsOpen U) (s : inner c ⊆ U) (p : IsOpen W) (m : w ∈ W) :
    ∃ f : Ball ≃ₜ Ball, f w = w ∧ (∀ x, f x ∈ A ↔ x ∈ A) ∧
      (∀ x ∈ Ball.edge, f x = x) ∧ (∀ x ∉ U, f x = x) ∧ ∀ x ∈ inner c, f x ∈ W := by
  obtain ⟨v, e, d, b⟩ := enlarge l o s
  obtain ⟨H, u, r, hw, hp, hz, hm⟩ := h c l (W ∩ {x | level x < c})
    (p.inter (isOpen_lt level_continuous continuous_const)) ⟨m, a⟩
  obtain ⟨f, fixed, pair, outer⟩ := stretch_collar k e (le_max_left v u) (max_lt d r)
  let g := (f.trans H).trans f.symm
  have q (x) (j : v ≤ level x) : g x = x := by
    change f.symm (H (f x)) = _
    rw [hz _ ((le_max_right ..).trans (outer x j)), Homeomorph.symm_apply_apply]
  refine ⟨g, ?_, ?_, ?_, fun x hx => q x (le_of_not_ge (fun z => hx (b z))), ?_⟩
  · change f.symm (H (f w)) = _
    rw [fixed w a.le, hw, f.symm_apply_eq]
    exact (fixed w a.le).symm
  · intro x
    change f.symm (H (f x)) ∈ A ↔ _
    rw [← pair, Homeomorph.apply_symm_apply, hp, pair]
  · exact fun x hx => q x (d.le.trans (show level x = 1 from hx).ge)
  intro x hx
  obtain ⟨y, z⟩ := hm x hx
  change f.symm (H (f x)) ∈ W
  rw [fixed x hx, f.symm_apply_eq.mpr (fixed (H x) (show level (H x) ≤ c from
    (show level (H x) < c from z).le)).symm]
  exact y

theorem relative_rays (s : StandardNear A poles) (h : Contracts A w)
    (u : level w < 1) (b : w ∈ A) : Relative A rays := by
  obtain ⟨v, d, k⟩ := s
  obtain ⟨t, e, l⟩ := exists_between (max_lt u d)
  have a := (le_max_left ..).trans_lt e
  have y := (le_max_right ..).trans_lt e
  have m : w ∈ inner t := a.le
  let D : Collapse.Data Ball := {
    q := crush l
    continuous := relevel_continuous (ramp_continuous l) (ramp_zero l)
    center := w
    marked := A
    boundary := Ball.edge
    inside := b
    separated := fun x j r => l.not_ge ((show level x = 1 from j).ge.trans
      ((crush_core l m x).mp r))
    unique := crush_unique l m
    shrink := by
      intro U W o g p n
      simp only [crush_core l m] at g ⊢
      exact localized h a l (fun _ z => k _ (y.trans z)) _ _ o (fun _ z => g _ z) p n }
  have fixed (x) (j : x ∈ Ball.edge) : D.q x = x := by
    obtain ⟨p, rfl⟩ := (mem_edge _).mp j
    change crush _ _ = _
    rw [crush_pt, ramp_one]
  obtain ⟨H, f, z⟩ := D.straighten (relevel_onto (ramp_continuous l) (ramp_zero l) (ramp_one l))
    fixed
  exact Relative.of_fixed H (fun p => f _ ((mem_edge _).mpr ⟨p, rfl⟩))
    (z.trans (crush_arc l m b (fun _ j => k _ (y.trans j))))

end Jones.Arborescent.Pillow.Geometry.SumBall
