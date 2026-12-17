import ArborescentTopology.FiniteGraph

/-!
# Uniqueness of the jet map along any integral winding in a trace
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Raw

def twistPerm : Equiv.Perm C := ⟨D,B,fun x => (cancel x).2,fun x => (cancel x).1⟩

theorem winding_col {n : ℤ} {x y : Expr} (w : Wind n x y) :
    y.col = (twistPerm ^ n) x.col := by
  induction w with
  | start => rw [zpow_zero,Equiv.Perm.one_apply]
  | down _ ih =>
    rw [Int.add_comm, zpow_add,zpow_one,Equiv.Perm.mul_apply,← ih]
    rfl
  | back _ ih =>
    rw [sub_eq_add_neg,Int.add_comm,zpow_add,zpow_neg,zpow_one,Equiv.Perm.mul_apply,← ih]
    rfl

theorem trace_wind {x y z d : Expr} (l : z.box) (q : z.vec.q.natAbs = 1)
    (w : Wind (z.vec.p*z.vec.q) x d) (h : Det (Expr.sum x y).col z.col) :
    Det d.col y.col ∧ Raw.K (Expr.sum x y).col z.col = Raw.K d.col y.col := by
  obtain ⟨e,u,f,k⟩ := Raw.absorb (x := x) (y := y) l q h
  rw [(winding_col w).trans (winding_col u).symm]
  exact ⟨f,k⟩

end Jones.Arborescent.Pillow.Geometry.Direct
