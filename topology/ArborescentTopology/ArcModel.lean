import ArborescentTopology.Compactify
import ArborescentTopology.Align

/-!
# The one-point compactification of a proper arc and its radial closure
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Topology unitInterval Collapse

open Ball SumBall

attribute [local irreducible] Ball.pt spoke hem

variable {A : Set Ball} {c : I}

theorem north_link (A : Set Ball) : north ∈ link A rays := by
  have b : 2 * (1 - ((1 : I) : ℝ)) = ((0 : I) : ℝ) := by norm_num
  exact Or.inr ⟨_, ⟨false, 0, rfl⟩, (hem_pt ..).trans (spoke_bottom b _).symm⟩

theorem rays_pt {r : I} (a : r ≠ 0) (p : Boundary) :
    pt r p ∈ rays ↔ p ∈ poles := by
  constructor
  · rintro ⟨i, t, e⟩
    obtain ⟨rfl, h | h⟩ := pt_eq.mp e
    · exact False.elim (a h)
    exact ⟨i, h⟩
  rintro ⟨i, rfl⟩
  exact ⟨i, r, rfl⟩

theorem first_hem (a : c < 1) (k : ∀ t : I, c < t → ∀ p, pt t p ∈ A ↔ p ∈ poles)
    (x : Ball) : hem false x ∈ link A rays ↔ x ∈ A := by
  refine ⟨?_, fun b => Or.inl ⟨x, b, rfl⟩⟩
  rintro (⟨y, b, h⟩ | ⟨y, b, h⟩)
  · exact (hem_eq.mp h).1 ▸ b
  obtain ⟨rfl, m | ⟨p, rfl⟩⟩ := hem_eq.mp h
  · contradiction
  exact (k 1 a p).mpr ((rays_pt one_ne_zero p).mp b)

theorem second_hem {r : I} (h : r ≠ 1) (p : Boundary) :
    hem true (pt r p) ∈ link A rays ↔ pt r p ∈ rays := by
  refine ⟨?_, fun b => Or.inr ⟨_, b, rfl⟩⟩
  rintro (⟨y, _, e⟩ | ⟨y, b, e⟩)
  · obtain ⟨rfl, m | ⟨q, k⟩⟩ := hem_eq.mp e.symm
    · contradiction
    exact False.elim (h (pt_eq.mp k).1.symm)
  exact (hem_eq.mp e).1 ▸ b

theorem compactify_link (a : c < 1) (k : ∀ t : I, c < t → ∀ p, pt t p ∈ A ↔ p ∈ poles)
    (x : Ball) (u : level x ≠ 1) :
    compactify (spanRadius a) x ∈ link A rays ↔ x ∈ A := by
  obtain ⟨⟨s, p⟩, rfl⟩ := pt_onto x
  rw [level_pt] at u
  rw [compactify_pt]
  let t := (spanRadius a).map s
  rcases le_or_gt s c with l | l
  · rw [spoke_top (span_inner a l), ← hem_pt, first_hem a k]
  have low : (c : ℝ) < 2 * (t : ℝ) := by
    have d : (c : ℝ) < s := l
    change (c : ℝ) < 2 * (((s : ℝ) + (ramp a s : ℝ))/2)
    linarith [(ramp a s).prop.1]
  have high : (t : ℝ) < 1 := show t < 1 from
    lt_of_le_of_ne (show t ≤ 1 from t.prop.2) (mt ((spanRadius a).is_one s).mp u)
  rw [k s l]
  rcases le_or_gt (2 * (t : ℝ)) 1 with j | j
  · let r : I := ⟨2 * (t : ℝ), by linarith [c.prop.1], j⟩
    have b : c < r := low
    rw [spoke_top (s := t) (r := r) rfl, ← hem_pt, first_hem a k, k _ b]
  let r : I := ⟨2 * (1 - (t : ℝ)), by constructor <;> linarith⟩
  have m : r ≠ 1 := (show (r : ℝ) < 1 by dsimp [r]; linarith).ne ∘ congrArg Subtype.val
  have n : r ≠ 0 := (show 0 < (r : ℝ) by dsimp [r]; linarith).ne' ∘ congrArg Subtype.val
  rw [spoke_bottom (s := t) (r := r) rfl, ← hem_pt, second_hem m, rays_pt n]

structure ArcModel (A : Set Ball) where
  map : Ball → Model
  continuous : Continuous map
  onto : Function.Surjective map
  pole : ∀ x, map x = north ↔ level x = 1
  unique : ∀ x y, map x = map y → level x ≠ 1 → x = y
  pair : ∀ x, level x ≠ 1 → (map x ∈ axis ↔ x ∈ A)

theorem arc_model (a : StandardNear A poles) (h : Unknotted (round '' link A rays)) :
    Nonempty (ArcModel A) := by
  obtain ⟨c, b, k⟩ := a
  obtain ⟨e, y, z⟩ := axial_model (north_link A) h
  let f := spanRadius b
  refine ⟨⟨e ∘ compactify f, e.continuous.comp (compactify_continuous f),
    e.surjective.comp (compactify_onto f), ?_, ?_, ?_⟩⟩
  · intro x
    rw [Function.comp_apply, ← y, e.injective.eq_iff, compactify_north]
  · exact fun _ _ g => compactify_inj f (e.injective g)
  · exact fun x u => (z _).trans (compactify_link b k x u)

end Jones.Arborescent.Pillow.Geometry.Three
