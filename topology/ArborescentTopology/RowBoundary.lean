import ArborescentTopology.StripFlip

/-!
# A strip row with all six internal edge names explicit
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

/-- The order on the vertical ends records column identity at both
cuts. Horizontal ends are in spatial order. -/
def border (after : Bool) (A B : Tile) (V U : Bridge)
    (l r a b c d h k x y w z : ι) :=
  [.wire h k] ++ V.draw a b w z ++ U.draw x y c d ++
    A.draw l h (endAt after w z) (endAt after x y) ++
    B.draw k r (endAt after z w) (endAt after y x)

def panel (after : Bool) (A B : Tile) (V U : Bridge) (l r a b c d : ι) : PatchList ι 6 :=
  border after A B V U (inl l) (inl r) (inl a) (inl b) (inl c) (inl d)
    (inr 0) (inr 5) (inr 1) (inr 2) (inr 3) (inr 4)

theorem panel_reduce (after : Bool) (A B : Tile) (V U : Bridge) (l r a b c d : ι) :
    Same (patch (panel after A B V U l r a b c d))
      (patch (n:=5) (V.draw (inl a) (inl b) (inr 3) (inr 4) ++
        U.draw (inr 1) (inr 2) (inl c) (inl d) ++
        A.draw (inl l) (inr 0) (endAt after (inr 3) (inr 4)) (endAt after (inr 1) (inr 2)) ++
        B.draw (inr 0) (inl r) (endAt after (inr 4) (inr 3)) (endAt after (inr 2) (inr 1)))) := by
  simp only [panel,border,List.cons_append,List.nil_append]
  refine (erase_wire (n:=5) 5 (inr 0) rfl _).trans ?_
  simp only [List.map_append,Bridge.draw_map,Tile.draw_map]
  cases after <;> exact .refl _

theorem draw_straight (a b c d : ι) :
    Bridge.draw a b c d .straight = [.wire a c, .wire b d] := rfl

theorem panel_cap (A B : Tile) (U : Bridge) (l r a b c d : ι) :
    Same (patch (panel false A B .straight U l r a b c d)) (patch (cap A B U l r a b c d)) := by
  refine (panel_reduce ..).trans ?_
  simp only [draw_straight,List.cons_append,List.nil_append]
  refine (erase_wire (n:=4) 3 (inl a) rfl _).trans ?_
  simp only [List.map_cons,List.map_append,Gate.map,Bridge.draw_map,Tile.draw_map]
  refine (erase_wire (n:=3) 3 (inl b) rfl _).trans ?_
  simp only [List.map_append,Bridge.draw_map,Tile.draw_map,List.append_assoc]
  exact patch_perm List.perm_append_comm

theorem panel_base (C D : Tile) (V : Bridge) (l r a b c d : ι) :
    Same (patch (panel true C D V .straight l r a b c d)) (patch (base C D V l r a b c d)) := by
  refine (panel_reduce ..).trans ?_
  refine (patch_perm ((List.perm_append_comm.append_right _).append_right _)).trans ?_
  simp only [draw_straight,List.cons_append,List.nil_append]
  refine (patch_perm (.swap ..)).trans ?_
  refine (erase_opposite (n:=4) 2 (inl d) rfl _).trans ?_
  simp only [List.map_cons,List.map_append,Gate.map,Bridge.draw_map,Tile.draw_map]
  refine (erase_opposite (n:=3) 1 (inl c) rfl _).trans ?_
  simp only [List.map_append,Bridge.draw_map,Tile.draw_map]
  apply relabel ((Equiv.swap 0 2).trans (Equiv.swap 0 1))
  simp only [List.map_append,Bridge.draw_map,Tile.draw_map]
  exact .refl _

theorem Slide.panel_same {A B C D : Tile} {V U : Bridge} (p : Slide ι A B C D V U)
    (l r a b c d : ι) :
    Same (patch (panel false A B .straight U l r a b c d))
      (patch (panel true C D V .straight l r a b c d)) :=
  (panel_cap ..).trans ((p ..).trans (panel_base ..).symm)

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
