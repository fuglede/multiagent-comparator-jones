import ArborescentTopology.StripJoin

/-!
# Changing the horizontal reference direction for a strip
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

namespace Strip

def Tile.flip : Tile → Tile
  | blank => blank
  | elbow r t => elbow (!r) t
  | cross s h i j => cross (!s) h (!i) j

def Bridge.flip : Bridge → Bridge
  | straight => straight
  | exchange s h i j => exchange (!s) (!h) j i

theorem append_same {A B C D : List (Gate ι)}
    (p : Same (plain A) (plain B)) (q : Same (plain C) (plain D)) :
    Same (plain (A ++ C)) (plain (B ++ D)) :=
  (Same.join_plain _ _).symm.trans ((p.join q).trans (Same.join_plain _ _))

theorem Tile.draw_flip (A : Tile) (l r b t : ι) :
    Same (plain (A.flip.draw l r b t)) (plain (A.draw r l b t)) := by
  cases A with
  | blank => exact append_same (wire_flip l r) (Same.refl (plain [.wire b t]))
  | elbow x _ => cases x <;> exact .refl _
  | cross => simp only [flip,draw,pass_first];exact .refl _

theorem Bridge.draw_flip (U : Bridge) (a b c d : ι) :
    Same (plain (U.flip.draw a b c d)) (plain (U.draw b a d c)) := by
  cases U with
  | straight => exact Same.perm (.swap ..)
  | exchange => simp only [flip,draw,pass_swap];exact .refl _

theorem cap_flip (A B : Tile) (U : Bridge) (l r a b c d : ι) :
    Same (patch (cap B.flip A.flip U.flip l r a b c d)) (patch (cap A B U r l b a d c)) := by
  refine (plain_hide _).symm.trans ?_
  refine Same.trans (Same.hide (append_same (append_same (B.draw_flip ..) (A.draw_flip ..))
    (U.draw_flip ..))) ((plain_hide _).trans ?_)
  apply relabel (Equiv.swap 1 2)
  simp only [cap,List.map_append,Tile.draw_map,Bridge.draw_map,Sum.map_inl,Sum.map_inr,id_eq,
    Equiv.swap_apply_left,Equiv.swap_apply_right,show Equiv.swap (1:Fin 3) 2 0 = 0 by decide]
  exact List.perm_append_comm.append_right _

theorem base_flip (C D : Tile) (V : Bridge) (l r a b c d : ι) :
    Same (patch (base D.flip C.flip V.flip l r a b c d)) (patch (base C D V r l b a d c)) := by
  refine (plain_hide _).symm.trans ?_
  refine Same.trans (Same.hide (append_same (append_same (V.draw_flip ..) (D.draw_flip ..))
    (C.draw_flip ..))) ((plain_hide _).trans ?_)
  apply relabel (Equiv.swap 0 1)
  simp only [base,List.map_append,Tile.draw_map,Bridge.draw_map,Sum.map_inl,Sum.map_inr,id_eq,
    Equiv.swap_apply_left,Equiv.swap_apply_right,show Equiv.swap (0:Fin 3) 1 2 = 2 by decide,
    List.append_assoc]
  exact List.perm_append_comm.append_left _

theorem Slide.flip {A B C D : Tile} {V U : Bridge} (p : Slide ι A B C D V U) :
    Slide ι B.flip A.flip D.flip C.flip V.flip U.flip := fun l r a b c d =>
  (cap_flip _ _ _ ..).trans ((p r l b a d c).trans (base_flip _ _ _ ..).symm)

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
