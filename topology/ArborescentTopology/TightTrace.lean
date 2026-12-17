import ArborescentTopology.Depth235

/-!
# Reducing without increasing the number of input crossing tiles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Assembly

namespace Budget

variable {x y z a b : Expr} {ρ : Marks}

theorem root_cost (h : Root x y a b) : x.cost + y.cost = a.cost + b.cost := by
  induction h with
  | thenDo _ _ l r => exact l.trans r
  | same => rfl
  | swap => exact Nat.add_comm _ _
  | turn => rfl
  | _ => simp only [Expr.cost]; omega

theorem winding (x : Expr) (n : ℤ) : ∃ d, Wind n x d ∧ d.cost = x.cost + n.natAbs := by
  induction n using Int.induction_on with
  | zero => exact ⟨_,.start,rfl⟩
  | succ i h =>
    obtain ⟨d,w,l⟩ := h
    exact ⟨_,.down w,by rw [Expr.cost,l];omega⟩
  | pred i h =>
    obtain ⟨d,w,l⟩ := h
    exact ⟨_,.back w,by rw [Expr.cost,l];omega⟩

theorem absorb_cost (a : z.box) (p : z.vec.q.natAbs = 1) (x : Expr) :
    ∃ d, Wind (z.vec.p * z.vec.q) x d ∧ d.cost ≤ x.cost + z.cost := by
  have v := leaf_cost a
  rw [length,p,depth_unit] at v
  obtain ⟨d,w,k⟩ := winding x (z.vec.p * z.vec.q)
  rw [Int.natAbs_mul,p,mul_one] at k
  exact ⟨d,w,by omega⟩

end Budget

end Jones.Arborescent.Pillow.Geometry.Direct
