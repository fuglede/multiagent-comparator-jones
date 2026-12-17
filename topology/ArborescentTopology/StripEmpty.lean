import ArborescentTopology.StripStraight

/-!
# Pushing an exchange through two empty cells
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

theorem draw_blank (l r b t : ι) :
    Tile.draw l r b t .blank = [.wire l r, .wire b t] := rfl

theorem cap_blank (A : Tile) (U : Bridge) (l r a b c d : ι) :
    Same (patch (cap A .blank U l r a b c d))
      (patch (n:=1) (A.draw (inl l) (inl r) (inl a) (inr 0) ++
        U.draw (inr 0) (inl b) (inl c) (inl d))) := by
  unfold cap
  refine (patch_perm (List.perm_append_comm.append_right _)).trans ?_
  simp only [draw_blank,List.cons_append,List.nil_append]
  refine (erase_opposite (n:=2) 0 (inl r) rfl _).trans ?_
  simp only [List.map_cons,List.map_append,Tile.draw_map,Bridge.draw_map,Gate.map]
  refine (erase_wire (n:=1) 0 (inl b) rfl _).trans ?_
  simp only [List.map_append,Tile.draw_map,Bridge.draw_map]
  exact .refl _

theorem base_blank (D : Tile) (V : Bridge) (l r a b c d : ι) :
    Same (patch (base .blank D V l r a b c d))
      (patch (n:=1) (V.draw (inl a) (inl b) (inr 0) (inl d) ++
        D.draw (inl l) (inl r) (inr 0) (inl c))) := by
  unfold base
  refine (patch_perm (List.perm_append_comm.append_right _)).trans ?_
  simp only [draw_blank,List.cons_append,List.nil_append]
  refine (erase_wire (n:=2) 2 (inl l) rfl _).trans ?_
  simp only [List.map_cons,List.map_append,Tile.draw_map,Bridge.draw_map,Gate.map]
  refine (erase_opposite (n:=1) 1 (inl d) rfl _).trans ?_
  simp only [List.map_append,Tile.draw_map,Bridge.draw_map]
  exact .refl _

theorem slide_empty (ι : Type) (U : Bridge) :
    Slide ι .blank .blank .blank .blank U U := by
  intro l r a b c d
  refine (cap_blank _ _ ..).trans (Same.trans ?_ (base_blank _ _ ..).symm)
  simp only [draw_blank,List.cons_append,List.nil_append]
  refine (patch_perm (.swap ..)).trans ((single_wire a _).trans ?_)
  refine Same.symm ((patch_perm List.perm_append_comm).trans ?_)
  simp only [List.cons_append,List.nil_append]
  refine (patch_perm (.swap ..)).trans ((patch_flip _ _ _).trans ((single_wire c _).trans ?_))
  simp only [List.map_cons,Gate.map,Bridge.draw_map]
  exact .refl _

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
