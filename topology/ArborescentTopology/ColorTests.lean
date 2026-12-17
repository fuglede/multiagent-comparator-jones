import ArborescentTopology.CircleTests

/-!
# The normalized bracket as a sum of products of local crossing weights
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

def joins (s : Bool) (a b c d : α) : Prop :=
  if s then a = d ∧ b = c else a = b ∧ c = d

/-- Incoming upper and lower colours, then outgoing upper and lower colours. -/
def box (x : ℝ) (c : Bool) (a b u v : α) :=
  ∑ s : Bool, localWeight x c s * if joins s a b u v then 1 else 0

def fits (π : Equiv.Perm (Visit n)) (f : Visit n → α) (i : Fin n) (s : Bool) :=
  joins s (f (π.symm (i,false))) (f (π.symm (i,true))) (f (i,false)) (f (i,true))

def legal (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) (f : Visit n → α) :=
  ∀ i, fits π f i (s i)

theorem legal_iff (f : Visit n → α) :
    legal π s f ↔ ∀ a b, Turn π s a b → f a = f b := by
  constructor
  · intro l a b h
    cases h with
    | along i b p =>
      have t := l i
      rw [p] at t
      cases b
      · exact t.1
      exact t.2
    | before i p =>
      have t := l i
      rw [p] at t
      exact t.1
    | after i p =>
      have t := l i
      rw [p] at t
      exact t.2
  intro h i
  cases t : s i
  · exact ⟨h _ _ (.before i t),h _ _ (.after i t)⟩
  exact ⟨h _ _ (.along i false t),h _ _ (.along i true t)⟩

def paint (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) (α : Type) :
    {f : Visit n → α // legal π s f} ≃ (Circuit π s → α) where
  toFun f := Quot.lift f.val ((legal_iff _).mp f.prop)
  invFun g := ⟨g ∘ Quot.mk _,(legal_iff _).mpr fun _ _ h => congrArg g (Quot.sound h)⟩
  left_inv _ := rfl
  right_inv g := funext fun y => by obtain ⟨x,rfl⟩ := Quot.exists_rep y;rfl


theorem number (π : Equiv.Perm (Visit n)) (s) (α : Type) [Fintype α] :
    (∑ f : Visit n → α, if legal π s f then (1:ℝ) else 0) = (Fintype.card α:ℝ)^(loops π s) := by
  have t := Nat.card_congr (paint π s α)
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype] at t
  rw [← Finset.sum_filter,Finset.sum_const,t, nsmul_eq_mul,mul_one,Nat.cast_pow]
  rfl

def vertex (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (x : ℝ) (f : Visit n → α) (i : Fin n) :=
  box x (c i) (f (π.symm (i,false))) (f (π.symm (i,true))) (f (i,false)) (f (i,true))

def partitionSum (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (x : ℝ) (α : Type) [Fintype α] :=
  ∑ f : Visit n → α, ∏ i, vertex π c x f i

theorem distribute (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (x : ℝ) (f : Visit n → α) :
    ∏ i, vertex π c x f i =
      ∑ s : Fin n → Bool, (∏ i, localWeight x (c i) (s i)) * if legal π s f then 1 else 0 := by
  change ∏ i, ∑ v : Bool, localWeight x (c i) v * (if fits π f i v then 1 else 0) = _
  rw [Fintype.prod_sum (κ := fun _ => Bool)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib,Fintype.prod_boole]
  unfold legal
  congr 2

theorem partition_eq (α : Type) [Fintype α] (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (x : ℝ) :
    partitionSum π c x α = ∑ s : Fin n → Bool, (∏ i, localWeight x (c i) (s i)) *
      (Fintype.card α:ℝ)^(loops π s) := by
  simp only [partitionSum,distribute]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum,number]

theorem partition_state (α : Type) [Fintype α] (q : delta x = (Fintype.card α:ℝ))
    (p : 0 < n) (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) :
    partitionSum π c x α = stateValue π c x * delta x := by
  rw [partition_eq,stateValue,Finset.sum_mul,← q]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (loops_pos p π s)]

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
