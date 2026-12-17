import ArborescentTopology.NetworkJets

/-!
# Recovering span without a sign convention at one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable {ι κ : Type}

variable {f g : ℝ → ℝ} {a b : ℤ → ℤ}

theorem Expands.neg (p : Expands f a) : Expands (fun x => -f x) (fun j => -a j) := by
  obtain ⟨S,u,e⟩ := p
  refine ⟨S,fun j v => by simp [u j v],?_⟩
  intro x t
  simp only [e _ t,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

theorem square_tests
    (p : ∀ x : ℝ, x ≠ 0 → (ofVisits π c).value x ^ 2 = (ofVisits τ d).value x ^ 2) :
    polynomial π c = polynomial τ d ∨ polynomial π c = fun k => -polynomial τ d k := by
  let S := {x : ℝ | x ≠ 0 ∧ stateValue π c x = stateValue τ d x}
  let T := {x : ℝ | x ≠ 0 ∧ stateValue π c x = -stateValue τ d x}
  have j : (S ∪ T).Infinite := by
    choose y w using exists_palette
    have l : Function.Injective y := by
      intro k r e
      have m := (w k).size
      rw [e,(w r).size,Fintype.card_fin,Fintype.card_fin,Nat.cast_inj] at m
      omega
    apply (Set.infinite_range_of_injective l).mono
    rintro _ ⟨i,rfl⟩
    have t := p _ (w i).ne
    rw [← Network.test _ (w i),← Network.test _ (w i),total_visits,total_visits,
      (w i).closed_eq,(w i).closed_eq,mul_pow,mul_pow] at t
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ (pow_ne_zero _ (w i).nonzero) t) with z|z
    · exact .inl ⟨(w i).ne,z⟩
    exact .inr ⟨(w i).ne,z⟩
  rcases infinite_union.mp j with q|q
  · exact .inl (interpolate q)
  have e := (expands_state π c).unique (expands_state τ d).neg q
  right
  funext k
  rw [← even_term,← even_term,e]

open Diagram

theorem square_projection {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : IsCircle K} {b : IsCircle L}
    (p : ∀ x : ℝ, x ≠ 0 → (P.diagram a).value x ^ 2 = (Q.diagram b).value x ^ 2) :
    P.polynomial a = Q.polynomial b ∨ P.polynomial a = fun k => -Q.polynomial b k := by
  obtain ⟨D⟩ := P.list
  obtain ⟨E⟩ := Q.list
  obtain ⟨u⟩ := a
  obtain ⟨v⟩ := b
  obtain ⟨π,r⟩ := Bracket.ordered D u
  obtain ⟨τ,s⟩ := Bracket.ordered E v
  rw [P.compute ⟨u⟩ r,Q.compute ⟨v⟩ s]
  apply square_tests
  intro x h
  rw [← (P.read ⟨u⟩ r).value h,← (Q.read ⟨v⟩ s).value h,p x h]

theorem squared_span {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : IsCircle K} {b : IsCircle L}
    (p : ∀ x : ℝ, x ≠ 0 → (P.diagram a).value x ^ 2 = (Q.diagram b).value x ^ 2)
    {r l} (t : P.polynomial a r ≠ 0) (v : P.polynomial a l ≠ 0) : r - l ≤ (m:ℤ) := by
  rcases square_projection p with j|j
  · rw [j] at t v
    exact Q.span b t v
  simp only [j,neg_ne_zero] at t v
  exact Q.span b t v

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
