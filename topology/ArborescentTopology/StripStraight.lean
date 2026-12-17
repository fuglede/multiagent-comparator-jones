import ArborescentTopology.StripRow

/-!
# Straight cuts and horizontal subdivisions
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

def pair (A B : Tile) (l r a b c d : ι) : PatchList ι 1 :=
  A.draw (inl l) (inr 0) (inl a) (inl c) ++ B.draw (inr 0) (inl r) (inl b) (inl d)

theorem cap_straight (A B : Tile) (l r a b c d : ι) :
    Same (patch (cap A B .straight l r a b c d)) (patch (pair A B l r a b c d)) := by
  unfold cap
  refine (patch_perm List.perm_append_comm).trans ?_
  refine (erase_opposite (n:=2) 1 (inl c) rfl _).trans ?_
  simp only [List.append_eq,List.cons_append,List.nil_append,List.map_cons,List.map_append,Tile.draw_map,Gate.map]
  refine (erase_opposite (n:=1) 1 (inl d) rfl _).trans ?_
  simp only [List.map_append,Tile.draw_map]
  exact .refl _

theorem base_straight (C D : Tile) (l r a b c d : ι) :
    Same (patch (base C D .straight l r a b c d)) (patch (pair C D l r b a d c)) := by
  refine (erase_wire (n:=2) 0 (inl a) rfl _).trans ?_
  simp only [List.append_eq,List.cons_append,List.nil_append,List.map_cons,List.map_append,Tile.draw_map,Gate.map]
  refine (erase_wire (n:=1) 1 (inl b) rfl _).trans ?_
  simp only [List.map_append,Tile.draw_map]
  exact .refl _

theorem straight_left (B : Tile) (l r a b c d : ι) :
    Same (patch (pair .blank B l r a b c d)) (plain (.wire a c :: B.draw l r b d)) := by
  refine (single_wire l _).trans ?_
  simp only [List.append_eq,List.cons_append,List.nil_append,List.map_cons,Gate.map,Tile.draw_map]
  exact .refl _

theorem straight_right (A : Tile) (l r a b c d : ι) :
    Same (patch (pair A .blank l r a b c d)) (plain (.wire b d :: A.draw l r a c)) := by
  unfold pair
  refine (patch_perm List.perm_append_comm).trans ?_
  refine (patch_flip _ _ _).trans ((single_wire r _).trans ?_)
  simp only [List.append_eq,List.cons_append,List.nil_append,List.map_cons,Gate.map,Tile.draw_map]
  exact .refl _

theorem slide_blank (ι : Type) (A : Tile) :
    Slide ι A .blank .blank A .straight .straight := by
  intro l r a b c d
  exact ((cap_straight _ _ ..).trans (straight_right _ ..)).trans
    ((base_straight _ _ ..).trans (straight_left _ ..)).symm

theorem slide_blank' (ι : Type) (B : Tile) :
    Slide ι .blank B B .blank .straight .straight := by
  intro l r a b c d
  exact ((cap_straight _ _ ..).trans (straight_left _ ..)).trans
    ((base_straight _ _ ..).trans (straight_right _ ..)).symm

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
