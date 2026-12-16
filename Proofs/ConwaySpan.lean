import Proofs.ConwayFirstEnds

/-!
The maximum-hand family has Jones span exactly 7n+6. This is a
statement about the actual total coefficients at the two ends and
vanishing outside the interval.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace FamilyPoly
open Laurent Examples

open Moves
abbrev repeated (k : Nat) := series false (copies k false)

theorem resize {p : Op} {l r u v : Int} (a : Ends p l r) (i : l = u) (j : r = v) :
    Ends p u v := i ▸ j ▸ a

theorem repeated_ends (k : Nat) :
    let n := (k:Int)+1
    Ends (X (repeated k)) (-3*n) (13*n) ∧
    Ends (Y (repeated k)) (-15*n+2) (13*n-2) ∧
    Ends (denOp (repeated k)) (-15*n) (-15*n) := by
  induction k with
  | zero => exact ⟨first_x,first_y,first_den⟩
  | succ k i =>
    obtain ⟨a,b,c⟩ := i
    have e : repeated (k+1) = .sum unitX (repeated k) := by
      unfold repeated copies
      rw [List.replicate_succ,series]
    dsimp only
    rw [e,prodX,prodY,prodDen,plus_symm]
    refine ⟨resize (first_x.prod a) (by omega) (by omega),?_,
      resize (first_den.prod c) (by omega) (by omega)⟩
    exact resize ((first_y.prod c).extend (first_x.prod b) (by omega) (by omega))
      (by omega) (by omega)

theorem closure_op (x y : Expr) : act (closed x (turn3 y)) =
    plus (Y y ∘ numOp x) (X y ∘ denOp x) := by
  funext f n
  change act (close (bracket x) (bracket (turn3 y))) f n = _
  have rot : bracket (turn3 y) = ((bracket y).2,(bracket y).1) := by
    simp only [turn3,bracket]
  rw [symm_act,pair_act,rot]
  rfl

theorem closed_ends (k : Nat) : Ends (act (closed (repeated k) partner))
    (-15*((k:Int)+2)+4) (13*((k:Int)+2)) := by
  obtain ⟨a,b,c⟩ := repeated_ends k
  have t := b.extend (loop_end.prod a) (by omega) (by omega)
  rw [plus_symm,← num_op] at t
  rw [partner,closure_op]
  exact resize ((first_y.prod t).inside (first_x.prod c) (by omega) (by omega))
    (by omega) (by omega)

theorem frame_sum (k : Nat) : writhe false (copies k false) = -5*((k:Int)+2) := by
  have e : twistSum false (copies k false) = -5*((k:Int)+1) := by
    induction k with
    | zero => rfl
    | succ k i =>
      unfold copies at *
      rw [List.replicate_succ,twistSum,i,frame]
      omega
  rw [writhe,e,frame]; omega

theorem signed_shift {p : Poly} {l r : Int} (h : Ends (act p) l r) (n s : Int)
    (u : V.UnitVal s) : Ends (act (times s n p)) (n+l) (n+r) := by
  have g : Ends (fun f j => s*f (j+n)) n n := by
    rcases u with e|e
    · rw [e]; simp only [Int.one_mul]
      constructor
      · intro f j t; exact t n (by omega) (by omega)
      · exact fun _ _ _ a => a
      · exact fun _ _ _ a => a
    · rw [e]; simp only [Int.neg_one_mul]; exact atom_end _
  have E : act (times s n p) = (fun f j => s*f (j+n)) ∘ act p := by
    funext f j
    simp only [Function.comp_apply,act,weight_times,Int.add_assoc]
  rw [E]
  exact g.prod h

theorem framed_ends (k : Nat) :
    Ends (act (polynomialA false (copies k false))) 4 (28*((k:Int)+2)) := by
  unfold polynomialA jones
  rw [frame_sum]
  apply resize (signed_shift (closed_ends k) _ _ _)
  all_goals first | omega | (unfold V.UnitVal; split <;> simp)

theorem sub_coeff (p : Poly) (k : Int) :
    coeff (substitute p) (-4*k) = coeff p k := by
  induction p with
  | nil => rfl
  | cons v p i =>
    obtain ⟨a,b⟩ := v
    unfold coeff at *
    rw [substitute,weight,weight,i]
    split <;> split <;> omega

def Span (p : Poly) (s : Int) :=
  ∃ l r, r-l = s ∧ coeff p l ≠ 0 ∧ coeff p r ≠ 0 ∧
    ∀ k, coeff p k ≠ 0 → l ≤ k ∧ k ≤ r

theorem extremes (k : Nat) : Span (readT (polynomialA false (copies k false))) (7*((k:Int)+1)+6) := by
  have e (i : Int) : coeff (readT (polynomialA false (copies k false))) i =
      coeff (polynomialA false (copies k false)) (-4*i) := by
    rw [← sub_coeff,polynomialA,represent false (copies k false)]
    rfl
  obtain ⟨a,b,c⟩ := (framed_ends k).coeff
  refine ⟨-7*((k:Int)+2),-1,by omega,?_,?_,?_⟩
  · rw [e,show -4*(-7*((k:Int)+2)) = 28*((k:Int)+2) by omega]
    exact b
  · rw [e]; exact a
  · intro j u
    rw [e] at u
    have := c _ u; omega

theorem span (n : Nat) (u : 0 < n) : Span (listT n n) (7*(n:Int)+6) := by
  unfold listT lastHand hands
  rw [ite_eq_right (by omega : ¬n=0),ite_eq_right (by omega : ¬n=0),Nat.sub_self,
    show copies 0 true = [] by rfl,List.append_nil]
  have e := extremes (n-1)
  rwa [show 7*(↑(n-1:Nat)+1:Int)+6=7*(n:Int)+6 by omega] at e

end FamilyPoly
end Jones.Arborescent.Raw
