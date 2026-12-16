import ArborescentTopology.Shrink

/-!
# Alexander's trick relative to the boundary of the round ball

At time t use the given map rescaled to the ball of radius t and
fix its exterior. The two formulas descend together, including t=0.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ball

open Topology unitInterval

def Fixed (f : Ball ≃ₜ Ball) := ∀ p, f (pt 1 p) = pt 1 p

attribute [local irreducible] pt shrink

private theorem mixed {f : Ball ≃ₜ Ball} (h : Fixed f) (t : I) (x : Ball)
    (r : I) (p : Boundary) :
    shrink t (f x) = pt (max t r) p ↔ shrink t x = pt (max t r) p := by
  constructor
  · intro e
    obtain ⟨_, a | a⟩ := shrink_outer (le_max_left t r) e
    · exact ((shrink_eq ..).mpr (Or.inl a)).trans e
    rw [f.injective (a.trans (h p).symm), ← a]
    exact e
  intro e
  obtain ⟨_, a | a⟩ := shrink_outer (le_max_left t r) e
  · exact ((shrink_eq ..).mpr (Or.inl a)).trans e
  rw [a, h, ← a]
  exact e

theorem scatter_fibers {f : Ball ≃ₜ Ball} (h : Fixed f) (x y : Domain) :
    scatter (.refl _) x = scatter (.refl _) y ↔ scatter f x = scatter f y := by
  rcases x with ⟨s, a⟩ | ⟨s, r, p⟩ <;> rcases y with ⟨t, b⟩ | ⟨t, u, q⟩
  all_goals simp only [scatter, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Homeomorph.refl_apply,
    id_eq]
  · by_cases e : s = t
    · subst t
      simp only [shrink_eq, f.injective.eq_iff]
    simp [e]
  · by_cases e : s = t
    · subst t
      rw [mixed h]
    simp [e]
  · by_cases e : s = t
    · subst t
      rw [eq_comm (a := pt _ _) (b := shrink _ _), eq_comm (a := pt _ _) (b := shrink _ _), mixed h]
    simp [e]

theorem alexander {f : Ball ≃ₜ Ball} (h : Fixed f) :
    ∃ H : Isotopy Ball, (∀ x, H.atTime 0 x = x) ∧ (∀ t, Fixed (H.atTime t)) ∧
      ∀ x, H.atTime 1 x = f x := by
  obtain ⟨e, he⟩ := common_quotient (scatter_quotient (.refl _)) (scatter_quotient f)
    (scatter_fibers h)
  have time (t : I) (x : Ball) : (e (t, x)).1 = t := by
    obtain ⟨a, k⟩ := (scatter_quotient (.refl _)).surjective (t, x)
    exact (congrArg Prod.fst ((congrArg e k).symm.trans (he a))).trans
      ((show (scatter f a).1 = (scatter (.refl _) a).1 by cases a <;> rfl).trans
        (congrArg Prod.fst k))
  let g (t : I) (x : Ball) := (e (t, x)).2
  have b (t : I) : Function.Bijective (g t) := by
    constructor
    · intro x y k
      exact (Prod.mk.inj (e.injective (Prod.ext ((time t x).trans (time t y).symm) k))).2
    intro x
    obtain ⟨⟨s, y⟩, k⟩ := e.surjective (t, x)
    have m : s = t := (time s y).symm.trans (congrArg Prod.fst k)
    subst s
    exact ⟨y, congrArg Prod.snd k⟩
  obtain ⟨H, hg⟩ := Isotopy.of_compact g e.continuous.snd b
  have outside (t r : I) (p : Boundary) (a : t ≤ r) :
      H.atTime t (pt r p) = pt r p := by
    have k : e (t, pt (max t r) p) = (t, pt (max t r) p) := he (.inr (t, r, p))
    rw [max_eq_right a] at k
    rw [hg]
    exact congrArg Prod.snd k
  refine ⟨H, ?_, fun t p => outside _ _ p t.prop.2, ?_⟩
  · intro x
    obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
    exact outside _ _ p r.prop.1
  intro x
  have k : e (1, shrink 1 x) = (1, shrink 1 (f x)) := he (.inl (1, x))
  rw [shrink_one, shrink_one] at k
  rw [hg]
  exact congrArg Prod.snd k

theorem Relative.of_fixed {A B : Set Ball} (f : Ball ≃ₜ Ball) (h : Fixed f)
    (k : f '' A = B) : Relative A B := by
  obtain ⟨H, e, m, d⟩ := alexander h
  exact ⟨H, e, m, (congrArg (fun u : Ball → Ball => u '' A) (funext d)).trans k⟩

theorem Relative.refl (A : Set Ball) : Relative A A :=
  Relative.of_fixed (.refl _) (fun _ => rfl) (Set.image_id _)

end Jones.Arborescent.Pillow.Geometry.Ball
