import Proofs.ConwaySpecialize

/-!
Derive U and the denominator monomial from the crossing words for
both hands. The factorization uses only multiplicativity of the
horizontal and denominator brackets and keeps all orders.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace FamilyPoly
open Laurent Examples

def U (z : Rat) := z^3+z^4-z^7
def factor (b : Bool) (a : Rat) := U (-(if b then a⁻¹ else a)^4)
def beta (b : Bool) (a : Rat) := -(if b then a else a⁻¹)^15

variable {a : Rat}

theorem flipA (x : Expr) : A (.turn x) a = B' x a := rfl
theorem flipB (x : Expr) : B' (.turn x) a = A x a := rfl

theorem steps (u : a ≠ 0) (x : Expr) :
    B' (.down x) a = a*A x a - a^3*B' x a ∧
    B' (.back x) a = a⁻¹*A x a - a⁻¹^3*B' x a := by
  have g : ev [(1,1)] a = a := by simp [ev,total]; grind
  have h : ev [(1,-1)] a = a⁻¹ := by unfold ev; rw [total,total,Rat.zpow_neg,Rat.zpow_one]; grind
  have t := Rat.mul_inv_cancel _ u
  unfold A B'
  simp only [bracket,compose,positive,negative,ev_add,ev_prod u,g,h,← delta.eq_def,delta_eq]
  grind

def core : Bool → Expr
  | false => turn3 lower
  | true => .turn (.sum (turn3 (twists true 2 .flat)) (.turn (twists false 3 .flat)))

theorem core_values (u : a ≠ 0) (b : Bool) :
    let t := if b then a⁻¹ else a
    let r := if b then a else a⁻¹
    A (core b) a = -t^7-r^5+r^9 ∧ den (core b) a = -t^3 := by
  have T : A .flat a = 1 := by simp [A,bracket,ev,total]; grind
  have S' : B' .flat a = 0 := rfl
  have P := Rat.mul_inv_cancel _ u
  cases b <;> unfold den <;>
    simp only [core,lower,Examples.left,Examples.right,turn3,twists,Moves.step,
      Bool.false_eq_true,ite_true,ite_false,flipA,flipB,(mul_sum u _ _).1,(mul_sum u _ _).2,
      (steps u _).1,(steps u _).2,(twists_step u _).1,(twists_step u _).2.1,T,S',delta_eq] <;> grind

theorem hand_values (u : a ≠ 0) (b : Bool) :
    A (hand b) a = beta b a * factor b a ∧ den (hand b) a = beta b a := by
  have p := Rat.mul_inv_cancel _ u
  have e := core_values u b
  have H : hand b = twists (!b) 6 (core b) := by cases b <;> rfl
  rw [H]
  cases b <;> simp only [twists,Moves.step,Bool.not_true,Bool.not_false,
    (twists_step u _).1,(twists_step u _).2.1,
    (twists_step u _).2.2.1,(twists_step u _).2.2.2,
    beta,factor,U,Bool.false_eq_true,ite_true,ite_false] at e ⊢ <;> grind

def factors (b : Bool) (a : Rat) : List Bool → Rat
  | [] => factor b a
  | c::cs => factor c a * factors b a cs

def phases (b : Bool) (a : Rat) : List Bool → Rat
  | [] => beta b a
  | c::cs => beta c a * phases b a cs

theorem many (u : a ≠ 0) (b : Bool) (cs : List Bool) :
    A (series b cs) a = phases b a cs * factors b a cs ∧
    den (series b cs) a = phases b a cs := by
  induction cs with
  | nil => exact hand_values u b
  | cons c cs i =>
    rw [series,(mul_sum u _ _).1,den_sum u,phases,factors,i.1,i.2,(hand_values u c).1,
      (hand_values u c).2]
    grind

theorem rotate_pair (u : a ≠ 0) (x y : Expr) :
    ev (closed x (turn3 y)) a = den x a * den y a + (1-delta a^2)*B' x a * B' y a := by
  have t : ev (closed x (turn3 y)) a =
      B' (.sum x (turn3 y)) a + delta a * A (.sum x (turn3 y)) a := by
    unfold closed numerator B' A
    rw [ev_add,ev_prod u]
    rfl
  rw [t,(mul_sum u _ _).1,(mul_sum u _ _).2]
  simp only [turn3,den,flipA,flipB]; grind

theorem polynomial (u : a ≠ 0) (b : Bool) (cs : List Bool) :
    let s2 := -(delta a)^2
    let p := phases b a cs * beta false a
    s2*ev (closed (series b cs) partner) a =
      p*(s2-(1+s2)*(1-factor false a)*(1-factors b a cs)) := by
  have X := (many u b cs).1
  have Y := (hand_values u false).1
  have D := (many u b cs).2
  have E := (hand_values u false).2
  dsimp only [partner]
  rw [rotate_pair u]
  unfold den at D E ⊢
  grind

end FamilyPoly
end Jones.Arborescent.Raw
