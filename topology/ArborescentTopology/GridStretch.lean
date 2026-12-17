import ArborescentTopology.GridPositions

/-!
# Stretching the grid without exchanging neighboring rows or columns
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

variable [NeZero N] {n : ℕ}

theorem Parallel.visit_order (h : Parallel P Q) (S : Set Bool) :
    SameOrder (visit (P:=P) (S:=S)) (visit ∘ label (h.names S)) := by
  refine same_order (h.component) rank_valid (fun a => rank_valid _) ?_
  intro a b w
  have v := ((h.component a).symm.trans w).trans (h.component b)
  rw [rank_lt a b w,rank_lt _ _ v,h.arc,h.arc]
  exact or_congr_right (and_congr_right (h.time_iff a b))

omit [NeZero N] in
theorem Parallel.swap_sides (h : Parallel P Q) (S : Set Bool) :
    (label (h.names S)) ∘ (sides fun a : Cross P S => forward P a.val) =
      (sides fun a : Cross Q S => forward Q a.val) ∘ (label (h.names S)) := by
  funext a
  change ((h.names S) a.1,a.2 ^^ !(forward P a.1.val)) =
    ((h.names S) a.1,a.2 ^^ !(forward Q a.1.val))
  rw [h.direction]

theorem Parallel.marks_order (h : Parallel P Q) (S : Set Bool) :
    SameOrder (marks P S) (marks Q S ∘ label (h.names S)) := by
  have w := (h.visit_order S).pull (sides fun a : Cross P S => forward P a.val)
  rw [Function.comp_assoc,h.swap_sides] at w
  exact w

theorem Parallel.move (h : Parallel P Q) (v : 1 < N) (p : Generic P) (q : Generic Q)
    (S : Set Bool) (c : Cell N → Bool) : Move (reading P S c) (reading Q S c) :=
  gauss_move S (h.marks_order S) (marks_inj v p S) (marks_inj v q S) (c := fun a : Cross P S => c a.val)
    (r := fun a : Cross Q S => c a.val) (fun _ => rfl)

theorem Parallel.together (h : Parallel P Q) (v : 1 < N) (p : Generic P) (q : Generic Q)
    (c : Cell N → Bool) : Together (data v p c) (data v q c) :=
  ⟨h.move v p q _ c,fun i => h.move v p q {i} c⟩

theorem Parallel.compare (h : Parallel P Q) (v : 1 < N) (p : Generic P) (q : Generic Q)
    (c : Cell N → Bool) (L : List (Cell N)) :
    Compare n L.length (cube v p c L) (cube v q c L) :=
  .localChange (fun s _ => .basic (.inl (h.together v p q (resolve c L s))))

theorem Parallel.connects (h : Parallel P Q) (v : 1 < N) (p : Generic P) (q : Generic Q)
    (k : ∀ i j, (P i).2 < (P j).2 ↔ (Q i).2 < (Q j).2) :
    Connects n (diagram v p) (diagram v q) := by
  rw [diagram,diagram,h.signs_eq k]
  exact .localChange (fun _ _ => .basic (.inl (h.together v p q _)))

theorem Parallel.order_one (h : Parallel P Q) (v : 1 < N) (p : Generic P) (q : Generic Q) :
    Connects 1 (diagram v p) (diagram v q) :=
  Compare.trans (cube_top (L:=[]) v p (signs P) (signs Q) le_rfl) (h.compare v p q _ [])

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
