import ArborescentTopology.StripLines

/-!
# The full rectangular network with a name at every side of each cell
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

variable {A B R : List (Index N)}

abbrev Socket (N : ℕ) := Cell N × Bool × Bool

def hor (k l : Index N) (t : Bool) : Socket N := ((k,l),false,t)
def ver (l k : Index N) (t : Bool) : Socket N := ((k,l),true,t)

def drawAt (P : Index N → Space) (S : Set Bool) (o : Cell N → Bool)
    (e : Equiv.Perm (Index N)) (k l) :=
  (atTile P S o k l).draw (hor k (e l) false) (hor k (e l) true) (ver l k false) (ver l k true)

/-- The extra horizontal permutation keeps the edge names attached to
positions while two columns move. -/
def drawLine (P : Index N → Space) (S : Set Bool) (o : Cell N → Bool)
    (e : Equiv.Perm (Index N)) (u : Socket N) (A : List (Index N)) (k) :=
  Strip.thread (fun l => hor k (e l)) u u A ++ A.flatMap (drawAt P S o e k)

def rails (u : Socket N) (R A : List (Index N)) :=
  A.flatMap fun l => Strip.thread (ver l) u u R

def board (P : Index N → Space) (S : Set Bool) (o : Cell N → Bool)
    (e : Equiv.Perm (Index N)) (u : Socket N) (A R : List (Index N)) :=
  R.flatMap (drawLine P S o e u A) ++ rails u R A

def shiftSocket (e : Equiv.Perm (Index N)) : Equiv.Perm (Socket N) :=
  { toFun := fun a => if a.2.1 then a else hor a.1.1 (e a.1.2) a.2.2
    invFun := fun a => if a.2.1 then a else hor a.1.1 (e.symm a.1.2) a.2.2
    left_inv := by rintro ⟨⟨k,l⟩,_|_,t⟩ <;> simp [hor]
    right_inv := by rintro ⟨⟨k,l⟩,_|_,t⟩ <;> simp [hor] }

theorem shift_draw (P : Index N → Space) (S o) (e : Equiv.Perm (Index N)) (k l) :
    (drawAt P S o (.refl _) k l).map (Gate.map (shiftSocket e)) = drawAt P S o e k l := by
  rw [drawAt,Tile.draw_map]
  rfl

theorem shift_line (P : Index N → Space) (S o) (e : Equiv.Perm (Index N)) (k l t A i) :
    (drawLine P S o (.refl _) (ver l k t) A i).map (Gate.map (shiftSocket e)) =
      drawLine P S o e (ver l k t) A i := by
  simp only [drawLine,List.map_append,List.map_flatMap,thread_map,shift_draw]
  rfl

theorem shift_board [NeZero N] (P : Index N → Space) (S o)
    (e : Equiv.Perm (Index N)) (k l t A R) :
    Move (network _ (board P S o (.refl _) (ver l k t) A R))
      (network _ (board P S o e (ver l k t) A R)) := by
  refine Move.rename (shiftSocket e) ?_
  simp only [board,List.map_append,rails,List.map_flatMap,shift_line,thread_map]
  exact .refl _

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
