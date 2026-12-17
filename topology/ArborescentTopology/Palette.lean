import ArborescentTopology.ColorTests

/-!
# An infinite collection of finite tests for equality of projected Jones polynomials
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

/-- Each loop has a free choice of one colour. The diagram with no
vertices is a single loop, which has no edge in the visit permutation. -/
def closed (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (x : ℝ) (α : Type) [Fintype α] :=
  if n = 0 then (Fintype.card α:ℝ) else partitionSum π c x α

structure Palette (x : ℝ) (α : Type) [Fintype α] : Prop where
  pos : 0 < x
  size : delta x = (Fintype.card α:ℝ)

variable {α : Type} [Fintype α]

theorem Palette.ne (h : Palette x α) : x ≠ 0 := h.pos.ne'

theorem Palette.nonzero (h : Palette x α) : delta x ≠ 0 :=
  (add_pos h.pos (inv_pos.mpr h.pos)).ne'

theorem Palette.closed_eq (h : Palette x α) (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) :
    closed π c x α = stateValue π c x * delta x := by
  rcases Nat.eq_zero_or_pos n with rfl|p
  · have a (s) : loops π s = 0 := by
      let : IsEmpty (Circuit π s) := ⟨fun z => by
        obtain ⟨v,_⟩ := Quot.exists_rep z
        exact Fin.elim0 v.1⟩
      simp [loops]
    simp [closed,stateValue,a,h.size]
  rw [closed,ite_eq_right p.ne']
  exact partition_state α h.size p π c

theorem exists_palette (k : ℕ) : ∃ x, Palette x (Fin (k+2)) := by
  let d := (k:ℝ)+2
  let x := (d+Real.sqrt (d^2-4))/2
  have t : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have g : 2 ≤ d := by unfold d;linarith
  have l : 0 < x := by unfold x;linarith [Real.sqrt_nonneg (d^2-4)]
  have q : x*x+1=d*x := by
    unfold x
    nlinarith [Real.sq_sqrt (show 0 ≤ d^2-4 by nlinarith)]
  refine ⟨x,l,?_⟩
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
  apply mul_right_cancel₀ l.ne'
  rw [delta,add_mul,inv_mul_cancel₀ l.ne']
  exact q

def Equal (π : Equiv.Perm (Visit n)) (c : Fin n → Bool)
    (τ : Equiv.Perm (Visit m)) (d : Fin m → Bool) :=
  ∀ (x : ℝ) (α : Type) [Fintype α], Palette x α → closed π c x α = closed τ d x α

theorem Equal.state (h : Equal π c τ d) : stateCoeff π c = stateCoeff τ d := by
  choose x p using exists_palette
  have j : Function.Injective x := by
    intro k l e
    have q := (p k).size
    rw [e,(p l).size,Fintype.card_fin,Fintype.card_fin,Nat.cast_inj] at q
    omega
  apply (expands_state _ _).unique (expands_state _ _)
  apply (Set.infinite_range_of_injective j).mono
  rintro _ ⟨k,rfl⟩
  have a := h _ _ (p k)
  rw [(p k).closed_eq,(p k).closed_eq] at a
  exact ⟨(p k).ne,mul_right_cancel₀ (p k).nonzero a⟩

theorem Equal.polynomial (h : Equal π c τ d) :
    Bracket.polynomial π c = Bracket.polynomial τ d := by
  funext k
  rw [← even_term,← even_term,h.state]

open Diagram

theorem Equal.projection {K L : Set RoundThree} {D : Crossings K n} {E : Crossings L m}
    {u : Angle ≃ₜ K} {v : Angle ≃ₜ L} (P : Projection K n) (Q : Projection L m)
    (a : Next (D.index u) π) (b : Next (E.index v) τ)
    (h : Equal π (Sense.signAt u D) τ (Sense.signAt v E)) :
    P.polynomial ⟨u⟩ = Q.polynomial ⟨v⟩ := by
  exact (P.compute ⟨u⟩ a).trans (h.polynomial.trans (Q.compute ⟨v⟩ b).symm)

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
