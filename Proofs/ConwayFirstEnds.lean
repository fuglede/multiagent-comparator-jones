import Proofs.ConwayEnds

/-!
The endpoints of the bracket for one hand. Separate the horizontal
term and the denominator bracket before taking more summands.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace FamilyPoly
open Laurent Examples

open Moves
def denOp (x : Expr) : Op := bottom (bracket x)
def numOp (x : Expr) : Op := top (bracket x)

theorem den_op (x : Expr) : denOp x = plus (X x) (act loop ∘ Y x) := by
  funext f n
  unfold denOp bottom ways X Y
  rw [interchange (bracket x).2 loop]
  rfl

theorem num_op (x : Expr) : numOp x = plus (act loop ∘ X x) (Y x) := by
  funext f n
  unfold numOp top ways X Y
  rw [interchange (bracket x).1 loop]
  rfl

theorem prodX (x y : Expr) : X (.sum x y) = X x ∘ X y := by
  funext f n; exact prod_act _ _ _ _

theorem prodY (x y : Expr) :
    Y (.sum x y) = plus (X x ∘ Y y) (Y x ∘ denOp y) := by
  funext f n
  simp only [Y,X,plus,Function.comp_apply,bracket,compose,add_act,prod_act,den_op]
  unfold plus
  simp only [Function.comp_apply]
  have E : act loop (act (bracket y).2 f) = act (bracket y).2 (act loop f) :=
    funext (interchange _ _ _)
  rw [distribute,interchange loop,prod_act,E]
  omega

theorem prodDen (x y : Expr) : denOp (.sum x y) = denOp x ∘ denOp y :=
  funext (fun _ => funext (fun _ => split_act _ _ _ _))

theorem flatX (f : Test) (n : Int) : X .flat f n = f n := by
  simp [X,bracket,act_cons,act_nil]
theorem flatY (f : Test) (n : Int) : Y .flat f n = 0 := rfl

theorem base_X (f : Test) (n : Int) :
    X lower f n = 2*f (n+1)-f (n+5)-2*f (n-3)+f (n-7) := by
  rw [lower,prodX]
  simp only [Examples.left,Examples.right,turn3,twists,Moves.step,Function.comp_apply,
    turn_X,turn_Y,down_X,down_Y,back_X,back_Y,flatX,flatY]
  grind

theorem base_Y (f : Test) (n : Int) :
    Y lower f n = -f (n+7)-f (n-5)+f (n-9) := by
  rw [lower,prodY,den_op]
  simp only [plus,Examples.left,Examples.right,turn3,twists,Moves.step,Function.comp_apply,
    turn_X,turn_Y,down_X,down_Y,back_X,back_Y,flatX,flatY,loop_act]
  grind

abbrev unitX := hand false

theorem first_X (f : Test) (n : Int) :
    X unitX f n = -f (n+13)-f (n+1)+f (n-3) := by
  simp only [unitX,hand,twists,Moves.step,turn3,back_X,turn_X,turn_Y,base_Y]
  grind

theorem first_Y (f : Test) (n : Int) :
    Y unitX f n = -f (n+3)+f (n+7)-f (n+11)+f (n-5)-f (n-9)+f (n-13) := by
  simp only [unitX,hand,twists,Moves.step,turn3,back_X,back_Y,turn_X,turn_Y,base_X,base_Y]
  grind

theorem first_den : Ends (denOp unitX) (-15) (-15) := by
  have E : denOp unitX = (fun f n => -f (n+(-15))) := by
    funext f n; rw [den_op]
    simp only [plus,Function.comp_apply,first_X,loop_act,first_Y]
    grind
  rw [E]; exact atom_end _

theorem first_x : Ends (X unitX) (-3) 13 := by
  constructor
  · intro f n h; rw [first_X]; have := h 13 (by decide) (by decide)
    have := h 1 (by decide) (by decide)
    have := h (-3) (by decide) (by decide)
    grind
  · intro f n h u; rw [first_X]; have := h 13 (by decide) (by decide)
    have := h 1 (by decide) (by decide); grind
  · intro f n h u; rw [first_X]; have := h (-3) (by decide) (by decide)
    have := h 1 (by decide) (by decide); grind

theorem first_y : Ends (Y unitX) (-13) 11 := by
  constructor
  · intro f n h; rw [first_Y]
    have := h 11 (by decide) (by decide)
    have := h (-13) (by decide) (by decide)
    have := h 7 (by decide) (by decide)
    have := h 3 (by decide) (by decide)
    have := h (-5) (by decide) (by decide)
    have := h (-9) (by decide) (by decide)
    grind
  · intro f n h u; rw [first_Y]
    have := h 11 (by decide) (by decide)
    have := h 7 (by decide) (by decide)
    have := h 3 (by decide) (by decide)
    have := h (-5) (by decide) (by decide)
    have := h (-9) (by decide) (by decide)
    grind
  · intro f n h u; rw [first_Y]
    have := h (-13) (by decide) (by decide)
    have := h 7 (by decide) (by decide)
    have := h 3 (by decide) (by decide)
    have := h (-5) (by decide) (by decide)
    have := h (-9) (by decide) (by decide)
    grind

end FamilyPoly
end Jones.Arborescent.Raw
