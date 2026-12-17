import ArborescentTopology.GridBoard

/-!
# Isolating the two tiles of a row and their common wire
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

def insideNames (i j k : Index N) : Fin 6 → Socket N :=
  ![hor k i true,ver i k true,ver j k true,ver i k false,ver j k false,hor k j false]

def stripLane (P Q : Index N → Space) (S : Set Bool) (i j : Index N) (o : Cell N → Bool) :=
  lane P Q S i j o (fun k => hor k i false) (fun k => hor k j true) (insideNames i j)

def twoTiles (P : Index N → Space) (S : Set Bool) (o : Cell N → Bool)
    (e : Equiv.Perm (Index N)) (i j k : Index N) :=
  [Gate.wire (hor k (e i) true) (hor k (e j) false)] ++
    drawAt P S o e k i ++ drawAt P S o e k j

def restLine (P : Index N → Space) (S : Set Bool) (o : Cell N → Bool) (e : Equiv.Perm (Index N))
    (u : Socket N) (A B : List (Index N)) (i j k : Index N) :=
  Strip.thread (fun l => hor k (e l)) (hor k (e i) false) u A ++
    Strip.thread (fun l => hor k (e l)) u (hor k (e j) true) B ++
    (A ++ B).flatMap (drawAt P S o e k)

theorem line_perm (P : Index N → Space) (S o) (e : Equiv.Perm (Index N)) (u A B i j k) :
    (drawLine P S o e u (A ++ i :: j :: B) k).Perm
      (twoTiles P S o e i j k ++ restLine P S o e u A B i j k) := by
  simp only [drawLine,twoTiles,restLine,thread_cut,List.flatMap_append,List.flatMap_cons]
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  ac_rfl

theorem two_left (P Q : Index N → Space) (S i j o k) :
    twoTiles P S o (.refl _) i j k = (stripLane P Q S i j o k).draw false := rfl

theorem two_right (P Q : Index N → Space) (S i j o k) :
    twoTiles Q S o (Equiv.swap i j) j i k = (stripLane P Q S i j o k).draw true := by
  simp only [twoTiles,drawAt,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rfl

theorem west_names (P Q : Index N → Space) (S i j o) :
    western (stripLane P Q S i j o) = ver i := by
  funext k t
  cases t <;> rfl

theorem east_names (P Q : Index N → Space) (S i j o) :
    eastern (stripLane P Q S i j o) = ver j := by
  funext k t
  cases t <;> rfl

theorem Columns.rest (h : Columns P Q i j) (g : Sorted P .x (A ++ i :: j :: B))
    (S o u k) :
    restLine Q S o (Equiv.swap i j) u A B j i k = restLine P S o (.refl _) u A B i j k := by
  have t l (e : l ∈ A ++ B) : Equiv.swap i j l = l :=
    Equiv.swap_apply_of_ne_of_ne (g.omit_pair e).1 (g.omit_pair e).2
  simp only [restLine,Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.refl_apply]
  congr 1
  · congr 1
    · exact thread_congr _ _ fun l w => congrArg (hor k) (t l (List.mem_append_left _ w))
    exact thread_congr _ _ fun l w => congrArg (hor k) (t l (List.mem_append_right _ w))
  apply List.flatMap_congr
  intro l w
  rw [drawAt,drawAt,t l w,h.exterior _ (g.omit_pair w).1 (g.omit_pair w).2]
  rfl

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
