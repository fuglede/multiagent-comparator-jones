import ArborescentTopology.CableRow

/-!
# Summing the intermediate colors of all the half twists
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

theorem first_weight (C : OpenBand) (s : Bool) (x : ℝ) (f : C.names → α) (a : Bool → α) :
    weightList x (Sum.elim f a) (addTurn C.ends s false C.rest) =
      weightList x f C.rest * twistBox x s (f ∘ entering C.ends) a := by
  rw [mul_comm]
  change _ * weightList x (Sum.elim f a) (C.rest.map (Gate.map inl)) = _
  rw [map_weight]
  rfl

theorem draw_next (C : OpenBand) (t : Fin (m+2) → Bool) :
    C.draw t = (C.turn (t 0) false).draw (t ∘ Fin.succ) := by
  simp only [OpenBand.draw,OpenBand.row,Function.comp_def,Fin.castSucc_zero,
    Fin.succ_castSucc,Fin.succ_last]

variable [Fintype α]

theorem draw_total (C : OpenBand) (t : Fin (m+1) → Bool) (x : ℝ) :
    total x α (C.draw t) =
      ∑ f : C.names → α, ∑ g : Fin m → Bool → α,
        weightList x f C.rest * chain x t (f ∘ entering C.ends) (f ∘ leaving C.ends) g := by
  induction m generalizing C with
  | zero =>
    have w : C.draw t =
        network _ ((if t 0 then C.ends.over else C.ends.under) :: C.rest) := by
      unfold OpenBand.draw closure
      rw [show Fin.last 0 = 0 from rfl]
      cases t 0 <;> rfl
    rw [w,total_network]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [closure_weight]
    simp [chain]
  | succ m ih =>
    rw [draw_next,ih]
    let e : ((C.turn (t 0) false).names → α) ≃ ((C.names → α) × (Bool → α)) :=
      Equiv.sumArrowEquivProdArrow C.names Bool α
    rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Equiv.sum_comp (Fin.consEquiv (n:=m) (fun _ => Bool → α)),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => ?_
    have y : Sum.elim f a ∘ entering (newEnds C.ends) = a := by
      funext i
      cases i <;> rfl
    have z : Sum.elim f a ∘ leaving (newEnds C.ends) = f ∘ leaving C.ends := by
      funext i
      cases i <;> rfl
    change weightList x (Sum.elim f a) (addTurn C.ends (t 0) false C.rest) *
      chain x (t ∘ Fin.succ) (Sum.elim f a ∘ entering (newEnds C.ends))
        (Sum.elim f a ∘ leaving (newEnds C.ends)) g =
      _ * chain x t _ _ (Fin.cons a g)
    rw [first_weight,y,z,chain_first,mul_assoc]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
