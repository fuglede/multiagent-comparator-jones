import ArborescentTopology.CableTrace

/-!
# The four factors at each doubled crossing agree with its ribbon tensor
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

def twistSigns : Event n m → Bool
  | inl (i,c,d) => (s i ^^ c) ^^ d
  | inr j => t j

def dye (f : Threads n → α) (a : Fin m → Bool → α) : Wire n m → α :=
  Sum.elim f (Function.uncurry a)

def localWeight (x : ℝ) (f : Threads n → α) (a : Fin m → Bool → α) :=
  factorAt x (dye f a) R.enter R.exit (twistSigns s t)

theorem weight_square (x : ℝ) (f : Threads n → α) (a : Fin m → Bool → α) (i : Fin n) :
    (∏ b : Bool × Bool, localWeight R s t x f a (inl (i,b))) =
      weightList x f (crossing (s i) i (some (i,false)) (some (i,true))
        (R.after (i,false)) (R.after (i,true))) := by
  let w (c d : Bool) := localWeight R s t x f a (inl (i,c,d))
  rw [Fintype.prod_prod_type,Fintype.prod_bool,Fintype.prod_bool,Fintype.prod_bool]
  change w true true * w true false * (w false true * w false false) = _
  rw [show w true true * w true false * (w false true * w false false) =
    w false true * (w true true * (w false false * w true false)) from by ac_rfl]
  simp only [w,localWeight,factorAt,Route.enter,Route.exit,copy,position,Route.advance,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,before_pick,
    crossing,weightList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rfl

theorem weight_original (x : ℝ) (f : Threads n → α) (a : Fin m → Bool → α) :
    (∏ y : Fin n × Bool × Bool, localWeight R s t x f a (inl y)) =
      weightList x f (bundle s some R.after) := by
  rw [Fintype.prod_prod_type,bundle,blocks_weight,entries,List.map_ofFn,List.prod_ofFn]
  exact (Fintype.prod_equiv (Fintype.equivFin (Fin n)).symm _ _ fun _ =>
    (weight_square R s t x f a _).symm).symm

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
