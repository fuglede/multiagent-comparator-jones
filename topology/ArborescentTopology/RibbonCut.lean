import ArborescentTopology.RibbonCircuit

/-!
# The capped double of every single circuit has circle value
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

def cutAfter (π : Equiv.Perm (ι × Bool)) (a v : ι × Bool) :=
  if π v = a then none else some (π v)

theorem cut_spine (π : Equiv.Perm (ι × Bool)) (a)
    (h : ∀ S : Set (ι × Bool), S.Nonempty → (∀ v ∈ S, π v ∈ S) → S = univ) :
    Spine (cutAfter π a) a := by
  constructor
  · intro i
    unfold cutAfter
    split <;> simp_all only [ne_eq,not_false_eq_true,reduceCtorEq,Option.some.injEq]
  · intro i j k
    unfold cutAfter at k
    split at k <;> split at k
    · exact π.injective (by solve_by_elim [Eq.trans,Eq.symm])
    · contradiction
    · contradiction
    exact π.injective (Option.some.inj k)
  intro T b d
  refine h T ⟨a,b⟩ ?_
  intro v g
  by_cases t : π v = a
  · rwa [t]
  exact d _ g _ (by simp [cutAfter,t])

variable {n : ℕ} {π : Equiv.Perm (Visit n)}

theorem cyclic_cap [Fintype α] (p : Palette x α) (h : Cyclic π) (s : Fin n → Bool)
    (a : Visit n) :
    capped (α:=α) (fun i => doubled x (s i)) (cutAfter π a) a = delta x :=
  (cut_spine π a h).double p s

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
