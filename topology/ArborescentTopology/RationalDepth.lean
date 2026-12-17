import ArborescentTopology.CutRemoval

/-!
# The subtractive Euclidean algorithm gives a lower bound for rational crossing cost
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

namespace Budget

variable {a b c : ℕ} {u v : ℤ} {x y z : Expr}

/-- Number of individual subtractions until one entry vanishes. -/
def depth (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else
    if a ≤ b then depth a (b-a) + 1 else depth (a-b) b + 1
termination_by a + b
decreasing_by all_goals omega

theorem depth_zero (a : ℕ) : depth a 0 = 0 := by rw [depth];simp

theorem depth_left (h : 0 < a) (l : a ≤ b) : depth a b = depth a (b-a) + 1 := by
  rw [depth,ite_eq_right (by omega),ite_eq_left l]

theorem depth_right (h : 0 < b) (l : b ≤ a) : depth a b = depth (a-b) b + 1 := by
  rcases l.eq_or_lt with rfl|u
  · rw [depth,ite_eq_right (by omega),ite_eq_left le_rfl,Nat.sub_self,depth_zero]
    rw [depth]
    simp
  rw [depth,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem depth_swap (a b : ℕ) : depth a b = depth b a := by
  by_cases z : a = 0 ∨ b = 0
  · rw [depth,ite_eq_left z,depth,ite_eq_left z.symm]
  rcases le_total a b with l|l
  · rw [depth_left (by omega) l,depth_right (by omega) l,depth_swap a (b-a)]
  rw [depth_right (by omega) l,depth_left (by omega) l,depth_swap (a-b) b]
termination_by a + b
decreasing_by all_goals omega

theorem depth_unit (a : ℕ) : depth 1 a = a := by
  induction a with
  | zero => exact depth_zero _
  | succ a h =>
    rw [depth_left (by decide) (by omega),Nat.succ_sub_one,h]

theorem depth_add (a b : ℕ) (u : 0 < a) :
    depth a (a+b) = depth a b + 1 := by
  rw [depth_left u (by omega),Nat.add_sub_cancel_left]

theorem depth_step (u v : ℤ) :
    depth u.natAbs (v+u).natAbs ≤ depth u.natAbs v.natAbs + 1 := by
  by_cases h : u = 0
  · subst u
    simp
  have t : 0 < u.natAbs := by omega
  by_cases j : v = 0
  · subst v
    rw [zero_add,Int.natAbs_zero,depth_left t le_rfl,Nat.sub_self]
  by_cases k : v + u = 0
  · rw [k,Int.natAbs_zero,depth_zero]
    exact Nat.zero_le _
  have f : (v+u).natAbs = u.natAbs+v.natAbs ∨
      v.natAbs = u.natAbs+(v+u).natAbs ∨ u.natAbs = v.natAbs+(v+u).natAbs := by omega
  rcases f with p|p|p
  · rw [p,depth_add _ _ t]
  · have l := depth_add _ (v+u).natAbs t
    rw [← p] at l
    omega
  have m : 0 < v.natAbs := by omega
  have n : 0 < (v+u).natAbs := by omega
  rw [depth_right n (by omega),depth_right m (by omega),
    show u.natAbs - (v+u).natAbs = v.natAbs by omega,
    show u.natAbs - v.natAbs = (v+u).natAbs by omega,depth_swap v.natAbs]
  omega

def length (x : V) := depth x.q.natAbs x.p.natAbs

theorem leaf_cost (a : x.box) : length x.vec ≤ x.cost := by
  induction x with
  | flat => exact (depth_zero 1).le
  | turn x ih =>
    simp only [length,Expr.vec,M.act,M.turn,zero_mul,one_mul,neg_mul,zero_add,add_zero,
      Int.natAbs_neg,Expr.cost]
    rw [depth_swap]
    exact ih a
  | down x ih =>
    simp only [length,Expr.vec,V.shift,one_mul,Expr.cost]
    exact le_trans (depth_step _ _) (Nat.add_le_add_right (ih a) _)
  | back x ih =>
    simp only [length,Expr.vec,V.shift,neg_mul,one_mul,Expr.cost]
    have h := depth_step (-x.vec.q) x.vec.p
    rw [Int.natAbs_neg] at h
    exact h.trans (Nat.add_le_add_right (ih a) _)
  | sum => exact False.elim a

end Budget

end Jones.Arborescent.Pillow.Geometry.Direct
