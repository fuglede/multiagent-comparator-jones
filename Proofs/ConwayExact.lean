import Proofs.ConwayMoveAction

/-!
The precise equivalence in the expression model. The forward
direction uses the strict gap. The reverse direction computes every
move at the level of Laurent coefficients, without using the gap.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Moves

open Laurent Tree Assembly

def Single (p : Poly) :=
  ∃ a k : Int, V.UnitVal a ∧ ∀ f n, act p f n = a*f (n+k)

def Monomial (p : Poly) :=
  ∃ a k : Int, V.UnitVal a ∧ ∀ n : Int, coeff p n = if n = k then a else 0

variable {x y z : Expr}

theorem Circle.full (h : Circle x y) : Single (closed x y) := by
  induction h with
  | round =>
    refine ⟨1,0,.inl rfl,fun f n => ?_⟩
    change act (close (bracket O) (bracket Vt)) f n = _
    rw [den_act]
    simp [bottom,ways,bracket,act_cons,act_nil]
  | @cap x y z e _ i =>
    obtain ⟨a,k,m,u,v⟩ := e.action
    obtain ⟨b,l,p,r⟩ := i
    refine ⟨a*b,k+l,signs_mul m p,fun f n => ?_⟩
    have t : act (closed x y) f n = a*act (closed x z) f (n+k) := by
      change act (close (bracket x) (bracket y)) f n =
        a*act (close (bracket x) (bracket z)) f (n+k)
      rw [symm_act,symm_act (bracket x) (bracket z),pair_act,pair_act]
      unfold ways
      unfold X at u
      unfold Y at v
      rw [u,v,Int.mul_add]
    rw [t,r,Int.mul_assoc,Int.add_assoc]
  | root r _ i =>
    obtain ⟨a,k,m,u⟩ := i
    exact ⟨a,k,m,fun f n => (root_act r f n).trans (u f n)⟩
  | @neutral x y _ i =>
    obtain ⟨a,k,m,u⟩ := i
    refine ⟨a,k,m,fun f n => ?_⟩
    change act (close (compose (bracket x) (bracket y)) (bracket O)) f n = _
    rw [flat_act,← top_act]
    exact u f n
  | slide b _ i =>
    obtain ⟨a,k,m,u⟩ := i
    refine ⟨a,k,m,fun f n => ?_⟩
    cases b
    · exact (slide_act positive _ _ _ f n).symm.trans (u f n)
    · exact (slide_act negative _ _ _ f n).symm.trans (u f n)
  | @split x y _ _ i j =>
    obtain ⟨a,k,m,u⟩ := i
    obtain ⟨b,l,p,v⟩ := j
    refine ⟨a*b,k+l,signs_mul m p,fun f n => ?_⟩
    change act (close (compose (bracket x) (bracket y)) (bracket Vt)) f n = _
    rw [den_act,split_act,← den_act]
    have e : bottom (bracket y) f = act (closed y Vt) f := funext (fun n => (den_act _ _ n).symm)
    change act (closed x Vt) (bottom (bracket y) f) n = _
    rw [e,u,v,Int.add_assoc,Int.mul_assoc]

theorem Circle.monomial (h : Circle x y) : Monomial (closed x y) := by
  obtain ⟨a,k,u,m⟩ := h.full
  refine ⟨a,k,u,fun n => ?_⟩
  have t := m (fun j => if j = n then 1 else 0) 0
  by_cases e : n = k
  · subst n; simpa [act,coeff] using t
  · simpa [act,coeff,e,Ne.symm e] using t

theorem small (e : Det x.col y.col) (u : K x.col y.col < 48) : Circle x y := by
  obtain ⟨b,p,t,k⟩ := assemble x y (fun _ => ⟨0,0⟩) e
  rw [← k] at u
  exact from_trace t ((Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.2.2.1
    (Rat.intCast_lt_intCast.mp (by simpa using u)))

theorem exact_result (x y : Expr) :
    (Circle x y ↔ Monomial (closed x y)) ∧
    (Circle x y ↔ Det x.col y.col ∧ K x.col y.col = 0) ∧
    (Circle x y ↔ Det x.col y.col ∧ K x.col y.col < 48) := by
  have a : Monomial (closed x y) → Det x.col y.col ∧ K x.col y.col = 0 := by
    rintro ⟨s,k,h,e⟩
    obtain ⟨_,_,p⟩ := closure x y
    exact p.monomial s k h e
  have b : Det x.col y.col ∧ K x.col y.col = 0 →
      Det x.col y.col ∧ K x.col y.col < 48 := by
    rintro ⟨e,k⟩; exact ⟨e,by rw [k]; decide +kernel⟩
  have c : Det x.col y.col ∧ K x.col y.col < 48 → Circle x y := fun p => small p.1 p.2
  exact ⟨⟨Circle.monomial,fun m => c (b (a m))⟩,⟨fun h => a h.monomial,fun h => c (b h)⟩,
    ⟨fun h => b (a h.monomial),c⟩⟩

end Moves
end Jones.Arborescent.Raw
