import ArborescentTopology.StripGates

/-!
# Sliding a row past an exchange of two columns for all six height orders
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

open Sum

variable {ι κ μ ν : Type}

open Model.Part

variable {u v w : Bool}

theorem Through.first (h : Through ι (!u) w v) : Through ι u v w := by
  intro s i j k a b c d e f
  refine Same.trans (Same.symm ?_) (Same.trans (h (!s) j i (!k) b a f e d c) ?_)
  · apply relabel (Equiv.swap 0 1)
    simp only [above,List.map_cons,List.map_nil,map_pass,Sum.map_inl,Sum.map_inr,id_eq,
      Equiv.swap_apply_left,Equiv.swap_apply_right,
      show Equiv.swap (0:Fin 3) 1 2 = 2 by decide,pass_swap,pass_last]
    exact (List.Perm.swap _ _ _).cons _
  apply relabel (Equiv.swap 0 2)
  simp only [below,List.map_cons,List.map_nil,map_pass,Sum.map_inl,Sum.map_inr,id_eq,
    Equiv.swap_apply_left,Equiv.swap_apply_right,
    show Equiv.swap (0:Fin 3) 2 1 = 1 by decide,pass_swap,pass_last]
  exact List.Perm.swap _ _ _

theorem Through.last (h : Through ι v u (!w)) : Through ι u v w := by
  intro s i j k a b c d e f
  refine Same.trans (Same.symm ?_) (Same.trans (h (!s) (!i) k j d c b a f e) ?_)
  · apply relabel (Equiv.swap 1 2)
    simp only [above,List.map_cons,List.map_nil,map_pass,Sum.map_inl,Sum.map_inr,id_eq,
      Equiv.swap_apply_left,Equiv.swap_apply_right,
      show Equiv.swap (1:Fin 3) 2 0 = 0 by decide,pass_swap,pass_first]
    exact List.Perm.swap _ _ _
  apply relabel (Equiv.swap 0 1)
  simp only [below,List.map_cons,List.map_nil,map_pass,Sum.map_inl,Sum.map_inr,id_eq,
    Equiv.swap_apply_left,Equiv.swap_apply_right,
    show Equiv.swap (0:Fin 3) 1 2 = 2 by decide,pass_swap,pass_first]
  exact (List.Perm.swap _ _ _).cons _

def Coherent (u v w : Bool) := u = w → v = u

theorem through_all (ι : Type) (q : Coherent u v w) : Through ι u v w := by
  have t := through_sorted ι
  cases u <;> cases v <;> cases w
  · exact Through.first (Through.last (Through.first t))
  · exact Through.first (Through.last t)
  · exact False.elim (Bool.noConfusion (q rfl))
  · exact Through.first t
  · exact Through.last (Through.first t)
  · exact False.elim (Bool.noConfusion (q rfl))
  · exact Through.last t
  exact t

theorem ordered_heights {x y z : ℝ} :
    Coherent (decide (y < x)) (decide (z < x)) (decide (z < y)) := by
  intro e
  by_cases a : y < x
  · have t : z < y := of_decide_eq_true (e.symm.trans (decide_eq_true a))
    simp [a,t.trans a]
  have k : ¬z < y := of_decide_eq_false (e.symm.trans (decide_eq_false a))
  simp [a,not_lt.mpr ((le_of_not_gt a).trans (le_of_not_gt k))]

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
