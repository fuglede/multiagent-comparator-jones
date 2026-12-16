import Proofs.SeifertTensor
import Proofs.ConwayForest

/-!
Derive the Alexander inputs for all annular windings directly from
the finite Fox sums. The connected four-vertex contraction and two
successive wheeled pairings will give the full tree evaluation.
-/
namespace Jones.Arborescent.LMO
open Lean.Grind Lean.Grind.OrderedRing Tree

def partialSum (a b n : Nat) : Rat × Rat × Rat :=
  (List.range n).foldl (fun (t,l,q) (i : Nat) =>
    let u : Rat := ((2*(i:Rat) - (a:Rat)+1)*(b:Rat))/2
    (t+1,l+u,q+u^2/2)) (0,0,0)

theorem partial_eq (a b n : Nat) : partialSum a b n =
    ((n:Rat), n*((n:Rat)-a)*b/2, n*((n:Rat)^2-1+3*((n:Rat)-a)^2)*b^2/24) := by
  induction n with
  | zero =>
    simp only [partialSum,List.range_zero,List.foldl_nil,Prod.mk.injEq]
    grind
  | succ n ih =>
    unfold partialSum at ih ⊢
    rw [List.range_succ,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,Prod.mk.injEq]
    grind

theorem centered (a b : Nat) :
    geometric a b = ((a:Rat),0,a*((a:Rat)^2-1)*b^2/24) := by
  change partialSum a b a = _
  rw [partial_eq]
  simp only [Prod.mk.injEq]; grind

theorem fox_all (a b : Nat) (h : 0 < a) :
    24*fromFox a b = ((a:Rat)^2-1)*((b:Rat)^2-1) := by
  have t : (a:Rat) ≠ 0 := by
    intro g
    have := Rat.natCast_inj.mp (show (a:Rat) = ((0:Nat):Rat) by simpa using g)
    omega
  unfold fromFox
  rw [centered,centered]
  have z : (a:Rat)*(a:Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ t
  simp only [Rat.div_def]
  grind

/-- If either slot is infinite the other is integral, and the
capped exterior contributes zero. -/
def annulus (x y : Int) : Rat :=
  if x = 0 ∨ y = 0 then 0 else fromFox x.natAbs y.natAbs

theorem annulus_eq {x y i : Int} (a : 0 ≤ x) (b : 0 ≤ y)
    (u : x = 0 → y = 1) (v : y = 0 → x = 1)
    (e : 24*i = (x^2-1)*(y^2-1)) : annulus x y = i := by
  unfold annulus
  split
  next h =>
    have : i = 0 := by
      rcases h with t|t
      · rw [u t] at e; simp at e; omega
      · rw [v t] at e; simp at e; omega
    rw [this]; decide +kernel
  next h =>
    have r := fox_all x.natAbs y.natAbs (by omega)
    have X : (x.natAbs:Rat) = (x:Rat) := by
      rw [← Rat.intCast_natCast,show (x.natAbs:Int) = x by omega]
    have Y : (y.natAbs:Rat) = (y:Rat) := by
      rw [← Rat.intCast_natCast,show (y.natAbs:Int) = y by omega]
    rw [X,Y] at r
    have g := congrArg (fun n : Int => (n:Rat)) e
    grind

end Jones.Arborescent.LMO
