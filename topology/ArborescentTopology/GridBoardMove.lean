import ArborescentTopology.GridOutside

/-!
# Exchange of adjacent columns on the entire rectangular network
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

theorem Columns.separate (h : Columns P Q i j) (g : Sorted P .x (A ++ i :: j :: B))
    (t : Sorted P .y R) {u : Socket N} (a : u.1.2 ≠ i) (b : u.1.2 ≠ j) (S o) :
    Separate (stripLane P Q S i j o) (u,u) (u,u) R (fringe P S o u A B R i j) := by
  have f k := col_out a b k u rfl
  exact ⟨t.unique,fun _ _ => inside_inj h.ne _,fun _ _ => left_out h.ne _ _,
    fun _ _ => right_out h.ne _ _,fun _ _ => ⟨f _,f _⟩,fun _ _ => ⟨f _,f _⟩,
    fun _ _ _ _ w => ⟨left_out h.ne _ _,right_out h.ne _ _,row_out w _ _⟩,
    fun _ _ => fringe_out a b g h.ne S o R _⟩

variable [NeZero N]

def gridNet (P : Index N → Space) (S : Set Bool) (o : Cell N → Bool)
    (l : Index N) (A R : List (Index N)) :=
  network (Socket N) (board P S o (.refl _) (ver l l (revV P l)) A R)

theorem Columns.grid (h : Columns P Q i j) (v : 1 < N)
    (g : Sorted P .x (A ++ i :: j :: B)) (t : Sorted P .y R)
    (a : l ≠ i) (b : l ≠ j) (w : Heights i j o z) (S) :
    Move (gridNet P S o l (A ++ i :: j :: B) R)
      (gridNet Q S o l (A ++ j :: i :: B) R) := by
  unfold gridNet
  rw [← h.revV]
  let u := ver l l (Sampling.revV P l)
  have f := (h.chain (fun k => hor k i false) (fun k => hor k j true) (insideNames i j)
    v w S t).move (h.separate g t (u:=u) a b S o)
  exact .trans (.permute (border_left ..)) (.trans f
    (.trans (.permute (h.border_right g S o u R).symm)
      (.symm (shift_board ..))))

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
