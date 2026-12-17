import ArborescentTopology.CableSkipping

/-!
# Deriving both component orders from the order on the whole cable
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

open Patch CircuitOrder

variable {R : Route n} {D : Sampling.Plan (Event n m)}
    {g : Event n m × Bool → Source} {k : Event n m → Bool}

variable {b : Bool} {i : Visit n}

theorem InOrder.from_row (p : InOrder R g) (h : Places D g k) (t : R.first = some i)
    (j : Fin (m+1)) : Reaches g b (inr j) i := by
  induction j using Fin.reverseInduction with
  | last => exact p.reach_first h (by rw [R.returning,t]; rfl)
  | cast j ih => exact p.skip h (R.on_row j) (by intro j;exact Sum.inr_ne_inl) ih

theorem InOrder.reach_next (p : InOrder R g) (h : Places D g k) (i : Visit n) :
    Reaches g b (inl (i,true)) (R.cycle i) := by
  by_cases t : some (R.cycle i) = R.first
  · have e : R.advance (m:=m) (inl (i,true)) = inr 0 := by
      rw [Route.advance,Route.after,ite_eq_left t];rfl
    exact p.skip h e (fun _ => Sum.inr_ne_inl) (p.from_row h t.symm _)
  exact p.reach_first h (by rw [Route.advance,Route.after,ite_eq_right t];rfl)

theorem InOrder.runs (p : InOrder R g) (h : Places D g k) (b : Bool) :
    Runs (paths g b) b R.cycle := by
  constructor
  · intro j
    rw [paths,h.owner]
    simp [copy,diag]
  intro i j
  have t : Reaches g b (retained b i) (R.cycle i) := by
    rw [retained]
    cases e : which b i
    · refine p.skip h (y:=inl (i,true)) rfl ?_ (p.reach_next h i)
      intro v a
      have d := Sum.inl.inj a
      have r : i = v := congrArg Prod.fst d
      subst v
      exact Bool.false_ne_true ((congrArg Prod.snd d).trans e).symm
    exact p.reach_next h i
  simp only [← at_retained]
  exact t j

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
