import ArborescentTopology.GridContinuity

/-!
# The assigned names agree across turns and through every empty cell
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

variable {s : Bool} {v : 1 < N} {f t : Index N → Prop}

variable [NeZero N] {w : Edges S (marks P S)}

theorem socket_joins (v : 1 < N) (p : Generic P) (w : Edges S (marks P S)) :
    Joins P S (socketName w) := by
  intro k a
  constructor
  · have t : (pred k).1 ∈ S := a
    have e := (socket_stop v p w t true).trans (leg_next v p t)
    have q := (socket_start v p w (k:=succ (pred k)) t false).trans e.symm
    rwa [succ_pred] at q
  exact ((socket_stop v p w a false).trans (leg_middle v p a)).trans
    (socket_start v p w a true).symm

omit [NeZero N] in
theorem terminal_same (p : Generic P) (k s) (h : i ≠ l) :
    terminal P k s l false i ↔ terminal P k s l true i := by
  simp [terminal,(coord_inj p k s).ne h]

theorem socket_runs (v : 1 < N) (p : Generic P) (w : Edges S (marks P S)) :
    Runs P S (socketName w) := by
  intro k s l a
  rw [SameSide,socket_leg,socket_leg]
  by_cases t : k.1 ∈ S
  · obtain ⟨x,y⟩ := not_or.mp (fun h => a.1 ⟨t,h⟩)
    exact cut_congr v p w (terminal_same p k s x) (terminal_same p k s y)
      fun i u => terminal_same p k s (fun e => a.2 (e ▸ u))
  simp [cutName,t]

def anchor (P : Index N → Space) (l) := ver l l (revV P l)

def anchorName (P : Index N → Space) (a : l.1 ∈ S) :=
  legName (S:=S) P l false a (fun _ => False)

theorem socket_anchor (v : 1 < N) (p : Generic P) (a : l.1 ∈ S) (w : Edges S (marks P S)) :
    socketName w (anchor P l) = anchorName P (l:=l) a := by
  have t := (socket_joins v p w l a).1
  rw [port_ver,Bool.xor_false] at t
  exact t.symm.trans (socket_start v p w a false)

theorem socket_onto (v : 1 < N) (p : Generic P) (w : Edges S (marks P S)) :
    Function.Surjective (socketName w) := by
  rintro (x|b)
  · exact ⟨_,(socket_directed v p w x).1⟩
  let k : Index N := (b.val,0)
  have t : k.1 ∈ S := b.prop.1
  exact ⟨anchor P k,(socket_anchor v p t w).trans (last_free (marks_inj v p S)
    (mark_ranks P S) b _)⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
