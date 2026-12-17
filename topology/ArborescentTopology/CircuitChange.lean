import ArborescentTopology.CircleNames

/-!
# Circuit equivalences under reversal and permutation of visits
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {n : ℕ} {π τ : Equiv.Perm (Visit n)} {s t c d : Fin n → Bool}

open Sense

def backwards (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) : Circuit π s → Circuit π.symm s :=
  Quot.lift (fun x => Quot.mk _ (π x)) (by
    intro x y h
    cases h with
    | along i b p =>
      rw [π.apply_symm_apply]
      symm
      simpa only [Bool.not_not,Equiv.symm_symm] using
        (Quot.sound (Turn.along (π := π.symm) i (!b) p))
    | before i p =>
      rw [π.apply_symm_apply,π.apply_symm_apply]
      exact Quot.sound (.after i p)
    | after i p => exact Quot.sound (.before i p))

theorem backwards_twice (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) (x : Circuit π s) :
    backwards π.symm s (backwards π s x) = x := by
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  exact congrArg (Quot.mk (Turn π s)) (π.symm_apply_apply x)

theorem loops_reverse (π : Equiv.Perm (Visit n)) (s) : loops π s = loops π.symm s :=
  Nat.card_congr (show Circuit π s ≃ Circuit π.symm s from
    ⟨_,_,backwards_twice π s,backwards_twice π.symm s⟩)

theorem polynomial_reverse (π : Equiv.Perm (Visit n)) (c) : polynomial π c = polynomial π.symm c := by
  funext k
  unfold polynomial evaluate
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [← loops_reverse π s]

variable {e : Equiv.Perm (Fin n)}

theorem commute_inverse {α : Type} {a b l : Equiv.Perm α} (h : ∀ i, l (a i) = b (l i))
    (i) : l (a.symm i) = b.symm (l i) := by
  apply b.injective
  rw [← h,b.apply_symm_apply,a.apply_symm_apply]

theorem Turn.rename (p : ∀ i, visits e (π i) = τ (visits e i)) (q : ∀ i, s i = t (e i))
    {x y} (h : Turn π s x y) : Turn τ t (visits e x) (visits e y) := by
  cases h with
  | along i b l =>
    rw [commute_inverse p]
    exact .along (e i) b ((q i).symm.trans l)
  | before i l =>
    rw [commute_inverse p,commute_inverse p]
    exact .before (e i) ((q i).symm.trans l)
  | after i l => exact .after (e i) ((q i).symm.trans l)

theorem loops_rename (p : ∀ i, visits e (π i) = τ (visits e i)) (q : ∀ i, s i = t (e i)) :
    loops π s = loops τ t := by
  have r (i) : visits e.symm (τ i) = π (visits e.symm i) := by
    change (visits e).symm _ = π ((visits e).symm _)
    rw [Equiv.symm_apply_eq, p,Equiv.apply_symm_apply]
  have z (i) : t i = s (e.symm i) := by rw [q,e.apply_symm_apply]
  apply Nat.card_congr
  refine Quot.congr (visits e) (fun x y => ⟨Turn.rename p q,fun h => ?_⟩)
  have w : Turn π s ((visits e).symm (visits e x)) ((visits e).symm (visits e y)) :=
    h.rename r z
  rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at w

theorem power_rename (p : ∀ i, c i = d (e i)) (q : ∀ i, s i = t (e i)) :
    power c s = power d t := by
  rw [power,power]
  conv_rhs => rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ weight (p i) (q i)

theorem polynomial_rename (p : ∀ i, visits e (π i) = τ (visits e i)) (q : ∀ i, c i = d (e i)) :
    polynomial π c = polynomial τ d := by
  have v : writhe c = writhe d := power_rename q (fun _ => rfl)
  let a := e.arrowCongr (Equiv.refl Bool)
  funext k
  rw [polynomial,polynomial,v,evaluate,evaluate]
  conv_rhs => rw [← Equiv.sum_comp a]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  have g (i) : s i = a s (e i) := congrArg s (e.symm_apply_apply i).symm
  rw [loops_rename p g,power_rename q g]

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
