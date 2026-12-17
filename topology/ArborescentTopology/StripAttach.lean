import ArborescentTopology.StripEmpty

/-!
# An endpoint on the first column with the other column in use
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

theorem lower_right (ι : Type) (s z i j : Bool) :
    Slide ι (.elbow true false) (.cross s z i j) .blank (.elbow true false)
      (.exchange s z i j) .straight := by
  intro l r a b c d
  refine (cap_straight _ _ ..).trans (Same.trans ?_ (base_blank _ _ ..).symm)
  simp only [pair,Bridge.draw,Tile.draw,List.cons_append,List.nil_append]
  refine (patch_flip _ _ _).trans ((single_wire a _).trans ?_)
  refine Same.symm ((patch_perm (.swap ..)).trans ((single_wire r _).trans ?_))
  simp only [List.map_cons,map_pass,List.map_nil]
  exact .refl _

theorem upper_left (ι : Type) (s z i j : Bool) :
    Slide ι (.elbow false true) .blank (.cross s z i j) (.elbow false true)
      .straight (.exchange s z i j) := by
  intro l r a b c d
  refine (cap_blank _ _ ..).trans (Same.trans ?_ (base_straight _ _ ..).symm)
  simp only [pair,Bridge.draw,Tile.draw,List.cons_append,List.nil_append]
  refine (single_wire l _).trans ?_
  refine Same.symm ((patch_perm (.swap ..)).trans ((patch_flip _ _ _).trans ?_))
  refine (single_wire c _).trans ?_
  simp only [List.map_cons,map_pass,List.map_nil]
  exact .refl _

theorem wire_pair (a b c d : ι) :
    Same (plain [.wire b d,.wire c a]) (plain [.wire a c,.wire b d]) := by
  refine (Same.perm (.swap ..)).trans ?_
  exact (Same.join_plain [.wire c a] [.wire b d]).symm.trans
    (((wire_flip _ _).join_left _).trans (Same.join_plain _ _))

theorem lower_left (ι : Type) (s z i j : Bool) :
    Slide ι (.elbow false false) .blank (.cross s z (!i) j) (.elbow false false)
      (.exchange s z i j) .straight := by
  intro l r a b c d
  refine ((cap_straight _ _ ..).trans (straight_right _ ..)).trans ?_
  refine (wire_pair a b l d).trans (Same.symm ?_)
  simp only [base,Bridge.draw,Tile.draw,List.cons_append,List.nil_append]
  refine (patch_perm (List.perm_append_comm (l₁:=[_,_]) (l₂:=[_]))).trans ?_
  refine (erase_opposite (n:=2) 2 (inr 0) rfl _).trans ?_
  simp only [List.append_eq,List.nil_append,List.map_cons,List.map_nil,map_pass]
  exact pass_ends s z i j a b l d

theorem upper_right (ι : Type) (s z i j : Bool) :
    Slide ι (.elbow true true) (.cross s z (!i) j) .blank (.elbow true true)
      .straight (.exchange s z i j) := by
  intro l r a b c d
  refine Same.trans ?_ ((base_straight _ _ ..).trans (straight_left _ ..)).symm
  simp only [cap,Bridge.draw,Tile.draw,List.cons_append,List.nil_append]
  refine (erase_wire (n:=2) 1 (inr 0) rfl _).trans ?_
  simp only [List.map_cons,List.map_nil,map_pass]
  exact (pass_starts s z i j r b c d).trans (Same.perm (.swap ..))

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
