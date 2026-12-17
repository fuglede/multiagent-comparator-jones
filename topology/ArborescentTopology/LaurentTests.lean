import ArborescentTopology.SphericalJones

/-!
# Recovering Laurent coefficients from an infinite set of evaluations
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

open Polynomial

def Expands (f : ℝ → ℝ) (a : ℤ → ℤ) :=
  ∃ S : Finset ℤ, (∀ j, j ∉ S → a j = 0) ∧
    ∀ x : ℝ, x ≠ 0 → f x = ∑ j ∈ S, (a j:ℝ) * x^j

variable {f g : ℝ → ℝ} {a b : ℤ → ℤ} {S T : Finset ℤ}

theorem extend (h : ∀ j, j ∉ S → a j = 0) (p : S ⊆ T) (x : ℝ) :
    ∑ j ∈ S, (a j:ℝ) * x^j = ∑ j ∈ T, (a j:ℝ) * x^j :=
  Finset.sum_subset p (fun j _ t => by rw [h _ t];simp)

theorem Expands.add (h : Expands f a) (l : Expands g b) :
    Expands (fun x => f x + g x) (fun i => a i + b i) := by
  obtain ⟨S,u,e⟩ := h
  obtain ⟨T,v,r⟩ := l
  refine ⟨S ∪ T,?_,?_⟩
  · intro j w
    simp only [Finset.mem_union,not_or] at w
    dsimp only
    rw [u _ w.1,v _ w.2,add_zero]
  intro x t
  dsimp only
  rw [e x t,r x t,extend u (Finset.subset_union_left (s₂ := T)),
    extend v (Finset.subset_union_right (s₁ := S))]
  simp only [Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem Expands.sum {α : Type} [Fintype α] {f : α → ℝ → ℝ} {a : α → ℤ → ℤ}
    (h : ∀ i, Expands (f i) (a i)) :
    Expands (fun x => ∑ i, f i x) (fun j => ∑ i, a i j) := by
  suffices ∀ S : Finset α, Expands (fun x => ∑ i ∈ S, f i x) (fun j => ∑ i ∈ S, a i j) from
    this _
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i S d ih =>
    simp only [Finset.sum_insert d]
    exact (h i).add ih

theorem Expands.mono (k j : ℤ) : Expands (fun x => (k:ℝ) * x^j)
    (fun r => if j = r then k else 0) :=
  ⟨{j},by intro r h;simp [Ne.symm (show r ≠ j by simpa using h)],by simp⟩

def clear (S : Finset ℤ) (a : ℤ → ℤ) (l : ℤ) : ℝ[X] :=
  ∑ j ∈ S, C (a j:ℝ) * X^(j-l).toNat

theorem clear_eval {l : ℤ} (h : ∀ j ∈ S, l ≤ j) (v : x ≠ 0) :
    (clear S a l).eval x = (∑ j ∈ S, (a j:ℝ) * x^j) * x^(-l) := by
  rw [clear,eval_finsetSum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i t
  rw [eval_mul,eval_C,eval_pow,eval_X,← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr (h i t)),sub_eq_add_neg,zpow_add₀ v,mul_assoc]

theorem clear_coeff {l j : ℤ} (h : ∀ i ∈ S, l ≤ i) (p : j ∈ S) :
    (clear S a l).coeff (j-l).toNat = (a j:ℝ) := by
  rw [clear,finsetSum_coeff,Finset.sum_eq_single_of_mem _ p]
  · simp
  intro i q v
  have t := h i q
  have z := h j p
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem Expands.unique (h : Expands f a) (l : Expands g b)
    (c : {x : ℝ | x ≠ 0 ∧ f x = g x}.Infinite) : a = b := by
  obtain ⟨S,u,e⟩ := h
  obtain ⟨T,v,r⟩ := l
  obtain ⟨k,w⟩ := (S ∪ T).bddBelow
  have p : ∀ i ∈ S ∪ T, k ≤ i := fun _ h => w h
  have q : clear (S ∪ T) a k = clear (S ∪ T) b k := by
    apply eq_of_infinite_eval_eq
    refine c.mono ?_
    rintro x ⟨z,t⟩
    change (clear _ _ _).eval x = (clear _ _ _).eval x
    rw [clear_eval p z,clear_eval p z,← extend u Finset.subset_union_left,
      ← extend v Finset.subset_union_right,← e _ z,← r _ z,t]
  funext j
  by_cases t : j ∈ S ∪ T
  · have eq := congrArg (fun P : ℝ[X] => P.coeff (j-k).toNat) q
    simp only [clear_coeff p t] at eq
    exact Int.cast_injective (α := ℝ) eq
  simp only [Finset.mem_union,not_or] at t
  rw [u j t.1,v j t.2]

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
