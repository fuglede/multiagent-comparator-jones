import ArborescentTopology.IntervalMove
import ArborescentTopology.Alexander

/-!
# Changing the radii of concentric balls
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ball

open Topology unitInterval

open Collapse

def level (x : Ball) : I :=
  ⟨radius x.val, by
    obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
    rw [pt_radius]
    exact r.prop⟩

theorem level_pt (r : I) (p : Boundary) : level (pt r p) = r := Subtype.ext (pt_radius _ _)

theorem level_continuous : Continuous level := by
  apply Continuous.subtype_mk
  unfold radius squares
  fun_prop

def edge : Set Ball := {x | level x = 1}

theorem mem_edge (x : Ball) : x ∈ edge ↔ ∃ p, pt 1 p = x := by
  obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
  change level (pt r p) = 1 ↔ ∃ q, pt 1 q = pt r p
  rw [level_pt]
  exact ⟨by rintro rfl; exact ⟨_, rfl⟩, by rintro ⟨q, h⟩; exact (pt_eq.mp h).1.symm⟩

def inner (c : I) : Set Ball := {x | level x ≤ c}

theorem inner_closed (c : I) : IsClosed (inner c) :=
  isClosed_le level_continuous continuous_const

theorem inner_compact (c : I) : IsCompact (inner c) := (inner_closed c).isCompact

private def pick := Function.surjInv pt_onto

def relevel (f : I → I) (x : Ball) := pt (f (pick x).1) (pick x).2

attribute [local irreducible] Ball.pt

theorem relevel_pt {f : I → I} (a : f 0 = 0) (t : I) (p : Boundary) :
    relevel f (pt t p) = pt (f t) p := by
  have b := pt_eq.mp (show pt (pick (pt t p)).1 (pick (pt t p)).2 = pt t p
    from Function.rightInverse_surjInv pt_onto _)
  rw [relevel, pt_eq]
  exact ⟨congrArg f b.1, b.2.imp_left (fun k => (congrArg f k).trans a)⟩

theorem relevel_continuous {f : I → I} (h : Continuous f) (a : f 0 = 0) :
    Continuous (relevel f) := by
  apply pt_quotient.continuous_iff.mpr
  simp only [Function.comp_def, relevel_pt a]
  exact pt_continuous.comp ((h.comp continuous_fst).prodMk continuous_snd)

theorem relevel_onto {f : I → I} (h : Continuous f) (a : f 0 = 0) (b : f 1 = 1) :
    Function.Surjective (relevel f) := by
  intro x
  obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
  obtain ⟨t, rfl⟩ := interval_surjective f h a b r
  exact ⟨pt t p, relevel_pt a t p⟩

theorem radial_change (f : Change) :
    ∃ H : Ball ≃ₜ Ball, ∀ t p, H (pt t p) = pt (f.map t) p := by
  have c := relevel_continuous f.continuous f.zero
  have k : Function.Injective (relevel f.map) := by
    intro x y
    obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
    obtain ⟨⟨s, q⟩, rfl⟩ := pt_onto y
    rw [relevel_pt f.zero, relevel_pt f.zero, pt_eq, pt_eq, f.is_zero,
      f.strict.injective.eq_iff]
    exact id
  let e := Equiv.ofBijective _ ⟨k, relevel_onto f.continuous f.zero f.one⟩
  exact ⟨e.toHomeomorphOfContinuousClosed c c.isClosedMap, relevel_pt f.zero⟩

theorem enlarge {c : I} (a : c < 1) {U : Set Ball} (h : IsOpen U) (l : inner c ⊆ U) :
    ∃ v : I, c < v ∧ v < 1 ∧ inner v ⊆ U := by
  by_cases e : Uᶜ.Nonempty
  · obtain ⟨x, b, m⟩ := h.isClosed_compl.isCompact.exists_isMinOn e
      level_continuous.continuousOn
    have q : c < level x := lt_of_not_ge (fun k => b (l k))
    obtain ⟨v, t, u⟩ := exists_between q
    exact ⟨v, t, u.trans_le (level x).prop.2, fun y g => by
      by_contra z
      exact u.not_ge ((m (show y ∈ Uᶜ from z)).trans (show level y ≤ v from g))⟩
  obtain ⟨v, t, u⟩ := exists_between a
  exact ⟨v, t, u, fun y _ => by by_contra z; exact e ⟨y,z⟩⟩

end Jones.Arborescent.Pillow.Geometry.Ball
