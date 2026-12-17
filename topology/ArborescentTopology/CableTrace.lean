import ArborescentTopology.CableOrder

/-!
# The given order certifies all consecutive edge labels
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

theorem InOrder.step (p : InOrder R g) (h : Places D g k) (i : Event n m × Bool) :
    position (directedOrder g (copy i) i) = R.advance (position i) := by
  have t := (h.compare i).2 (R.advance (position i))
  have u := congrArg phase (le_antisymm t (p _ _ _))
  rw [CircuitOrder.value,CircuitOrder.value] at u
  exact h.unique_time _ (sub_left_inj.mp u)

theorem InOrder.edges (p : InOrder R g) (h : Places D g k) (i : Event n m × Bool) :
    R.enter (order g i) = R.exit i := by
  have e : copy (order g i) = copy i := by
    rw [← h.owner,← h.owner]
    exact (order_spec h.inj i).1
  rw [Route.enter,Route.exit,e]
  cases t : copy i
  · have l := p.step h i
    rw [t] at l
    exact congrArg (fun w => before w false) l
  have l := p.step h (order g i)
  rw [e,t,directedOrder,ite_eq_left rfl,Equiv.symm_apply_apply] at l
  exact congrArg (fun w => before w true) l.symm

theorem InOrder.trace (p : InOrder R g) (h : Places D g k) :
    Trace g R.enter R.exit :=
  ⟨h.inj,h.full,R.enter_all (p.surjective h),p.edges h⟩

variable [Fintype α]
local instance (n m : ℕ) : DecidableEq (Wire n m) := fun _ _ => Classical.propDecidable _
theorem InOrder.evaluate (p : InOrder R g) (h : Places D g k)
    (w : Palette x α) : total x α D.pair.both =
      ∑ f : Wire n m → α, ∏ i, factorAt x f R.enter R.exit D.signAt i :=
  (p.trace h).drawing D k h.shape w

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
