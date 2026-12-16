import Proofs.ConwayConvolution

/-!
Bracket soundness of the move system. Retain the entire Laurent
polynomial, up to a single signed monomial shared by both matchings.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Moves

open Laurent
def X (d : Expr) := act (bracket d).1
def Y (d : Expr) := act (bracket d).2

theorem turn_X (d : Expr) (f : Test) (n : Int) : X (.turn d) f n = Y d f n := rfl
theorem turn_Y (d : Expr) (f : Test) (n : Int) : Y (.turn d) f n = X d f n := rfl
theorem down_X (d : Expr) (f : Test) (n : Int) : X (.down d) f n = X d f (n-1) := by
  simp [X,bracket,compose,positive,prod_act,act_cons,act_nil,Int.sub_eq_add_neg]
theorem back_X (d : Expr) (f : Test) (n : Int) : X (.back d) f n = X d f (n+1) := by
  simp [X,bracket,compose,negative,prod_act,act_cons,act_nil]
theorem down_Y (d : Expr) (f : Test) (n : Int) :
    Y (.down d) f n = X d f (n+1) - Y d f (n+3) := by
  unfold X Y
  simp only [bracket,compose,positive,prod_act,add_act,act_cons,act_nil,loop_act]
  grind
theorem back_Y (d : Expr) (f : Test) (n : Int) :
    Y (.back d) f n = X d f (n-1) - Y d f (n-3) := by
  unfold X Y
  simp only [bracket,compose,negative,prod_act,add_act,act_cons,act_nil,loop_act]
  grind

def Equal (x y : Expr) :=
  ∃ a k : Int, V.UnitVal a ∧
    (∀ f n, X x f n = a*X y f (n+k)) ∧ ∀ f n, Y x f n = a*Y y f (n+k)

theorem signs_mul {a b : Int} (h : V.UnitVal a) (g : V.UnitVal b) : V.UnitVal (a*b) := by
  unfold V.UnitVal at *; grind

variable {x y z : Expr}

theorem Move.action (h : Move x y) : Equal x y := by
  induction h with
  | same => exact ⟨1,0,.inl rfl,by simp,by simp⟩
  | sym _ i =>
    obtain ⟨a,k,m,u,v⟩ := i
    refine ⟨a,-k,m,fun f n => ?_,fun f n => ?_⟩
    · rw [u]; unfold V.UnitVal at m; grind
    · rw [v]; unfold V.UnitVal at m; grind
  | trans _ _ i j =>
    obtain ⟨a,k,m,u,v⟩ := i
    obtain ⟨b,l,p,r,s⟩ := j
    refine ⟨a*b,k+l,signs_mul m p,fun f n => ?_,fun f n => ?_⟩
    · rw [u,r,Int.add_assoc,Int.mul_assoc]
    · rw [v,s,Int.add_assoc,Int.mul_assoc]
  | turn _ i => obtain ⟨a,k,m,u,v⟩ := i; exact ⟨a,k,m,v,u⟩
  | twist b _ i =>
    obtain ⟨a,k,m,u,v⟩ := i
    refine ⟨a,k,m,fun f n => ?_,fun f n => ?_⟩
    all_goals cases b <;> simp only [step,down_X,back_X,down_Y,back_Y,u,v] <;> grind
  | cancel b d =>
    refine ⟨1,0,.inl rfl,fun f n => ?_,fun f n => ?_⟩
    all_goals cases b <;> simp only [Bool.not_true,Bool.not_false,step,down_X,back_X,
      down_Y,back_Y] <;> grind
  | half _ => exact ⟨1,0,.inl rfl,by simp [turn_X,turn_Y],by simp [turn_X,turn_Y]⟩
  | curl b =>
    refine ⟨-1,if b then -3 else 3,.inr rfl,fun f n => ?_,fun f n => ?_⟩
    all_goals cases b <;> simp only [step,down_X,back_X,down_Y,back_Y] <;>
      simp [X,Y,bracket,act_cons,act_nil] <;> grind
  | braid b _ =>
    refine ⟨-1,if b then -3 else 3,.inr rfl,fun f n => ?_,fun f n => ?_⟩
    all_goals cases b <;> simp only [Bool.not_true,Bool.not_false,step,down_X,back_X,
      down_Y,back_Y,turn_X,turn_Y,ite_true,Bool.false_eq_true,ite_false] <;> grind

end Moves
end Jones.Arborescent.Raw
