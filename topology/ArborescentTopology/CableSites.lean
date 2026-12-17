import ArborescentTopology.CableCircuit

/-!
# The four crossings over each double point and the additional twists
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

open Patch CircuitOrder

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {s : Fin n → Bool}
    {f : Visit n → Source} {b : Bool}

/-- Each original crossing lies under a square of four crossings.
There are also m half twists and one final clasp. -/
abbrev Event (n m : ℕ) := (Fin n × Bool × Bool) ⊕ Fin (m+1)

def copy : Event n m × Bool → Bool
  | (inl (_,c,d),v) => if v then d else c
  | (inr _,v) => v

def diag (b : Bool) (i : Fin n) : Event n m := inl (i,b,b)

def paths (g : Event n m × Bool → Source) (b : Bool) : Visit n → Source :=
  fun i => g (diag b i.1,i.2)

variable {D : Sampling.Plan (Event n m)} {g : Event n m × Bool → Source}
    {k : Event n m → Bool}

structure Places (D : Sampling.Plan (Event n m)) (g : Event n m × Bool → Source)
    (k : Event n m → Bool) : Prop where
  shape : D.atMark = g ∘ Sampling.sides k
  owner : ∀ i, (g i).1 = copy i
  diagonal : ∀ b i, D.positive (diag b i) = k (diag b i)

theorem Places.inj (h : Places D g k) : Function.Injective g := by
  have t := D.inj
  rw [h.shape] at t
  exact Function.Injective.of_comp_right t (Sampling.sides k).surjective

theorem Places.full (h : Places D g k) (b : Bool) : ∃ i, (g i).1 = b :=
  ⟨(inr 0,b),h.owner _⟩

theorem Places.at (h : Places D g k) (i : Event n m) (b : Bool) :
    (D.atMark (i,b)).1 = copy (i,b ^^ !(k i)) := by
  rw [h.shape,Function.comp_apply,h.owner]
  rfl

theorem Places.keep (h : Places D g k) (i : Event n m) (b : Bool) :
    ((D.atMark (i,false)).1 ∈ ({b} : Set Bool) ∧ (D.atMark (i,true)).1 ∈ ({b} : Set Bool)) ↔
      ∃ j, i = diag b j := by
  rw [h.at,h.at,mem_singleton_iff,mem_singleton_iff]
  rcases i with ⟨j,c,d⟩|j
  · cases k (inl (j,c,d)) <;> simp [copy,diag,and_comm]
  cases k (inr j) <;> cases b <;> simp [copy,diag]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
