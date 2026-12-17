import ArborescentTopology.TriangleRoots

/-!
# Actions on pairs of complex coordinates modulo simultaneous sign
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Triangle

open Complex

def signs : Setoid Pair where
  r x y := x = y ∨ x = -y
  iseqv := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro x y (rfl|rfl)
      · exact .inl rfl
      exact .inr (neg_neg y).symm
    rintro x y z (rfl|rfl) h
    · exact h
    rcases h with rfl|rfl
    · exact .inr rfl
    exact .inl (neg_neg z)

abbrev Points := Quotient signs

def pt (x : Pair) : Points := Quotient.mk signs x

theorem same (x y : Pair) : pt x = pt y ↔ x = y ∨ x = -y :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := signs) h⟩

abbrev Action := Equiv.Perm Points

variable {a : ℂ} {n : ℕ} {f : Pair → Pair} {s : Action}

theorem Root.acts (u : Root a n) (h : Recurrence f (a + a⁻¹))
    (p : ∀ x, f (-x) = -f x) :
    ∃ t : Action, ∀ x, t (pt x) = pt (f x) := by
  let d : Points → Points := Quotient.map f (by
    rintro x y (rfl|rfl)
    · exact Or.inl rfl
    exact Or.inr (p y))
  have b : Function.Semiconj pt f d := fun _ => rfl
  have t (z : Points) : d^[n] z = z := by
    induction z using Quotient.inductionOn with
    | _ x =>
      change d^[n] (pt x) = pt x
      rw [← b.iterate_right n x,u.iterate h]
      exact (same _ _).mpr (.inr rfl)
  cases n with
  | zero =>
    have e := u.power
    rw [pow_zero] at e
    norm_num at e
  | succ k =>
    refine ⟨⟨d,d^[k],?_,?_⟩,fun _ => rfl⟩
    · intro z
      exact (Function.iterate_succ_apply d k z).symm.trans (t z)
    intro z
    exact (Function.iterate_succ_apply' d k z).symm.trans (t z)

theorem Root.order (u : Root a n) (h : Recurrence f (a + a⁻¹))
    (e : ∀ x, s (pt x) = pt (f x)) : s ^ n = 1 := by
  have b : Function.Semiconj pt f s := fun x => (e x).symm
  apply Equiv.ext
  intro z
  induction z using Quotient.inductionOn with
  | _ x =>
    change (s^n) (pt x) = pt x
    rw [Equiv.Perm.coe_pow,← b.iterate_right n x,u.iterate h]
    exact (same _ _).mpr (.inr rfl)

end Jones.Arborescent.Pillow.Geometry.Triangle
