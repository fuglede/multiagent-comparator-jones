import ArborescentTopology.CableSquare

/-!
# The remaining factors give the half twists and their clasp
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

variable (R : Route n) (s : Fin n → Bool) (t : Fin (m+1) → Bool)

theorem entering_color (f : Threads n → α) (a : Fin m → Bool → α) (i : Fin (m+1))
    (b : Bool) : dye f a (before (inr i) b) =
      (Fin.cons (α:=fun _ => Bool → α) (f ∘ entering (joining R.first)) a i) b := by
  induction i using Fin.cases with
  | zero => cases b <;> rfl
  | succ i => simp [before,dye]

theorem leaving_color (f : Threads n → α) (a : Fin m → Bool → α) (b : Bool) :
    dye f a (before (R.advance (inr (Fin.last m))) b) =
      (f ∘ leaving (joining R.first)) b := by
  rw [R.returning,before_pick]
  cases b <;> rfl

theorem row_weight (x : ℝ) (f : Threads n → α) (a : Fin m → Bool → α) :
    (∏ j, localWeight R s t x f a (inr j)) =
      chain x t (f ∘ entering (joining R.first)) (f ∘ leaving (joining R.first)) a := by
  rw [Fin.prod_univ_castSucc,chain]
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [localWeight,factorAt,twistSigns,Route.enter,Route.exit,copy,position,
      Bool.false_eq_true,ite_true,ite_false,R.on_row,entering_color R,Fin.cons_succ]
    rfl
  simp only [localWeight,factorAt,twistSigns,Route.enter,Route.exit,copy,position,
    Bool.false_eq_true,ite_true,ite_false,leaving_color R,entering_color R]
  rfl

theorem all_weights (x : ℝ) (f : Threads n → α) (a : Fin m → Bool → α) :
    (∏ j, localWeight R s t x f a j) =
      weightList x f (bundle s some R.after) *
        chain x t (f ∘ entering (joining R.first)) (f ∘ leaving (joining R.first)) a := by
  rw [Fintype.prod_sum_type,weight_original,row_weight]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
