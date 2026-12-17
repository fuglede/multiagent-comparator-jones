import ArborescentTopology.GridPanel

/-!
# Splitting off the full outer network on either side of the exchange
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

def fringe (P : Index N → Space) (S : Set Bool) (o : Cell N → Bool)
    (u : Socket N) (A B R : List (Index N)) (i j : Index N) :=
  R.flatMap (restLine P S o (.refl _) u A B i j) ++ rails u R (A ++ B)

theorem rails_perm (u : Socket N) (A B R i j) :
    (rails u R (A ++ i :: j :: B)).Perm
      (Strip.thread (ver i) u u R ++ Strip.thread (ver j) u u R ++ rails u R (A ++ B)) := by
  simp only [rails,List.flatMap_append,List.flatMap_cons]
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  ac_rfl

theorem board_perm (P : Index N → Space) (S o) (e : Equiv.Perm (Index N))
    (u : Socket N) (A B R i j) :
    (board P S o e u (A ++ i :: j :: B) R).Perm
      ((R.flatMap (twoTiles P S o e i j) ++ Strip.thread (ver i) u u R ++
        Strip.thread (ver j) u u R) ++
        (R.flatMap (restLine P S o e u A B i j) ++ rails u R (A ++ B))) := by
  have t := (List.Perm.flatMap_left R (fun k _ => line_perm P S o e u A B i j k)).trans
    (flat_pair (twoTiles P S o e i j) (restLine P S o e u A B i j) R)
  refine (t.append (rails_perm u A B R i j)).trans ?_
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  ac_rfl

theorem border_left (P Q : Index N → Space) (S o) (u : Socket N) (A B R i j) :
    (board P S o (.refl _) u (A ++ i :: j :: B) R).Perm
      (initial (stripLane P Q S i j o) .straight (u,u) (u,u) R ++ fringe P S o u A B R i j) := by
  have t := (stack_perm (stripLane P Q S i j o) false (u,u) (u,u) R).symm
  rw [west_names,east_names] at t
  have e : twoTiles P S o (.refl _) i j = fun k => (stripLane P Q S i j o k).draw false :=
    funext (fun _ => two_left ..)
  refine (board_perm ..).trans ?_
  rw [e]
  simp only [initial,ite_self]
  exact t.append_right _

theorem Columns.border_right (h : Columns P Q i j) (g : Sorted P .x (A ++ i :: j :: B))
    (S o) (u : Socket N) (R) :
    (board Q S o (Equiv.swap i j) u (A ++ j :: i :: B) R).Perm
      (finalRows (stripLane P Q S i j o) .straight (u,u) (u,u) R ++ fringe P S o u A B R i j) := by
  have t := (stack_perm (stripLane P Q S i j o) true (u,u) (u,u) R).symm
  rw [west_names,east_names] at t
  have e : twoTiles Q S o (Equiv.swap i j) j i = fun k => (stripLane P Q S i j o k).draw true :=
    funext (fun _ => two_right ..)
  refine (board_perm ..).trans ?_
  rw [e,show restLine Q S o (Equiv.swap i j) u A B j i = restLine P S o (.refl _) u A B i j from
    funext (h.rest g _ _ _)]
  refine List.Perm.append (List.Perm.trans ?_ t) (.refl _)
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  ac_rfl

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
