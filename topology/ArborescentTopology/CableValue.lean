import ArborescentTopology.CableTwistWeights

/-!
# Recovering both closure values from the order and signs in a drawing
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

local instance (n m : ℕ) : DecidableEq (Wire n m) := fun _ _ => Classical.propDecidable _

def dyeEquiv (n m : ℕ) (α : Type) :
    (Wire n m → α) ≃ ((Threads n → α) × (Fin m → Bool → α)) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.curry _ _ _))

variable {s : Fin n → Bool} {t : Fin (m+1) → Bool}

theorem InOrder.total [Fintype α] (p : InOrder R g) (h : Places D g k)
    (w : D.signAt = twistSigns s t) (l : Palette x α) :
    Model.total x α D.pair.both = Model.total x α ((R.band s).draw t) := by
  let e : (Wire n m → α) ≃ (((R.band s).names → α) × (Fin m → Bool → α)) :=
    dyeEquiv n m α
  rw [p.evaluate h l,w,draw_total,← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => ?_
  exact all_weights R s t x f a

theorem InOrder.value (p : InOrder R g) (h : Places D g k)
    (w : D.signAt = twistSigns s t) (u : x ≠ 0) :
    D.pair.both.value x = ((R.band s).draw t).value x := by
  refine D.pair.both.laurent.test (Network.laurent _) ?_ u
  intro y α _ l
  rw [← Network.test _ l,← Network.test _ l]
  exact p.total h w l

theorem InOrder.evaluates (p : InOrder R g) (h : Places D g k)
    (w : D.signAt = twistSigns s t) (v : ∀ b, Runs (paths g b) b R.cycle)
    {A : Network} (z : Move A (core R.cycle s)) :
    Evaluates A (OpenBand.row m (R.band s) (t ∘ Fin.castSucc)) (t (Fin.last m)) D.pair := by
  refine ⟨fun _ l => p.value h w l,fun b => Move.trans (h.part b ?_ (v b)) z.symm⟩
  intro i
  rw [w]
  simp [twistSigns,diag]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
