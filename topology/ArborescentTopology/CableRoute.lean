import ArborescentTopology.CableRowSum

/-!
# Cutting an arbitrary circuit, including a circle with no marked visits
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

variable {n m : ℕ}

abbrev Sockets (n : ℕ) := Port (Fin n)
abbrev Threads (n : ℕ) := Names (Fin n) (Sockets n)

structure Route (n : ℕ) where
  cycle : Equiv.Perm (Visit n)
  single : Cyclic cycle
  first : Sockets n
  found : ∀ _ : Visit n, first ≠ none

namespace Route

def after (R : Route n) (v : Visit n) : Sockets n :=
  if some (R.cycle v) = R.first then none else some (R.cycle v)

theorem covered (R : Route n) (w : Sockets n) :
    w = R.first ∨ ∃ v, R.after v = w := by
  by_cases t : w = R.first
  · exact .inl t
  right
  cases w with
  | none =>
    obtain ⟨j,e⟩ := Option.ne_none_iff_exists'.mp (Ne.symm t)
    exact ⟨R.cycle.symm j,by simp [after,← e]⟩
  | some i => exact ⟨R.cycle.symm i,by simp [after,t]⟩

def band (R : Route n) (s : Fin n → Bool) : OpenBand where
  names := Threads n
  ends := joining R.first
  rest := bundle s some R.after
  caps y α _ h := by
    change total y α (withEnds s some R.after (endsAt R.first)) = _
    rw [total_ends]
    cases t : R.first with
    | some a =>
      have u : R.after = cutAfter R.cycle a := by
        funext i
        simp [after,t,cutAfter]
      rw [u,← (cut_spine R.cycle a R.single).double h s,capped]
      simp only [ends_weight,mul_right_comm (cup _) (cup _)]
    | none =>
      have : IsEmpty (Fin n) := ⟨fun i => R.found (i,false) t⟩
      let : Unique (Port (Fin n)) :=
        ⟨⟨none⟩,fun p => by cases p with
          | none => rfl
          | some v => exact isEmptyElim v.1⟩
      rw [← Equiv.sum_comp (Equiv.funUnique (Port (Fin n)) (Pair α)).symm,h.size,← cup_close]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [ends_weight,Fintype.prod_empty,mul_one]
      rfl

end Route

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
