import ArborescentTopology.StripActivity

/-!
# Reading a tile, including the two possible corners of a row
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

open Screen.Bracket.Model.Strip

variable {ι : Type} {k l : Index N} {o : Cell N → Bool} {z : Bool}

def revH (P : Index N → Space) (k) := decide ((P (succ k)).1.1 < (P k).1.1)
def revV (P : Index N → Space) (l) := decide ((P l).1.2 < (P (pred l)).1.2)

def spanX (P : Index N → Space) (k l) :=
  decide (withinLeg (P k).1.1 (P (succ k)).1.1 (P l).1.1)

def spanY (P : Index N → Space) (k l) :=
  decide (withinLeg (P (pred l)).1.2 (P l).1.2 (P k).1.2)

def chosen (S : Set Bool) (k : Index N) := decide (k.1 ∈ S)

def live (P : Index N → Space) (S : Set Bool) (k l) := chosen S l && spanY P k l

def here (k l : Index N) := k = l ∨ succ k = l

def rightTurn (P : Index N → Space) (k l) := if k = l then !(revH P k) else revH P k

def topTurn (P : Index N → Space) (k l) := if k = l then revV P l else !(revV P l)

def atTile (P : Index N → Space) (S : Set Bool) (o : Cell N → Bool) (k l : Index N) : Strip.Tile :=
  if here k l then Strip.turn (rightTurn P k l) (topTurn P k l) (chosen S k)
  else site true (o (k,l)) (revH P k) (revV P l) (chosen S k && spanX P k l && live P S k l)

theorem at_turn (a : here k l) (P : Index N → Space) (S o) :
    atTile P S o k l = Strip.turn (rightTurn P k l) (topTurn P k l) (chosen S k) :=
  ite_eq_left a

theorem at_site (a : ¬here k l) (P : Index N → Space) (S o) :
    atTile P S o k l =
      site true (o (k,l)) (revH P k) (revV P l) (chosen S k && spanX P k l && live P S k l) :=
  ite_eq_right a

theorem face_turn (P : Index N → Space) (k l) :
    Facing (rightTurn P k l) (topTurn P k l) (revH P k) (revV P l) := by
  unfold rightTurn topTurn Facing
  by_cases a : k = l <;> cases revH P k <;> cases revV P l <;> simp [a]

theorem hit_grid :
    (chosen S k && spanX P k l && live P S k l) = true ↔ (k,l) ∈ hits P S := by
  simp only [live,chosen,spanX,spanY,Bool.and_eq_true,decide_eq_true_eq,hits,Hit,mem_ofPred_eq]
  tauto

theorem Hit.at_cross (u : (k,l) ∈ hits P S) (o) :
    atTile P S o k l = .cross true (o (k,l)) (revH P k) (revV P l) := by
  have t := Hit.indices u.2.2
  rw [at_site (not_or.mpr ⟨t.1,t.2.1⟩),hit_grid.mpr u]
  rfl

theorem no_tile (a : ¬here k l) (u : (k,l) ∉ hits P S) (o) : atTile P S o k l = .blank := by
  rw [at_site a]
  exact ite_eq_right (mt hit_grid.mp u)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
