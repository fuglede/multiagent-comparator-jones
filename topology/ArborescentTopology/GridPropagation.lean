import ArborescentTopology.LinePropagation

/-!
# Propagation from a crossing or the start of a leg to its far corner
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

variable {g : Socket N → Prop} {u : Socket N}

structure Flow (P : Index N → Space) (S : Set Bool) (u : Socket N)
    (A R : List (Index N)) (g : Socket N → Prop) : Prop where
  x : Sorted P .x A
  y : Sorted P .y R
  lines : Lines P u A R g
  joins : Joins P S g
  runs : Runs P S g
  outlets : ∀ i, g (markPort (P:=P) (S:=S) i true)

theorem Flow.hit (d : Flow P S u A R g) (a : lineCell k s l ∈ hits P S) :
    g (legPort P k s l true) := by
  let x : Cross P S × Bool := (⟨lineCell k s l,a⟩,s)
  have e : arcIndex x = k := by cases s <;> simp [x,lineCell,arcIndex,pred_succ]
  have f : crossIndex x = l := by cases s <;> rfl
  have t := d.outlets ((readNames P S).symm x)
  change g (visitPort (readNames P S ((readNames P S).symm x)) true) at t
  rw [Equiv.apply_symm_apply,← cross_port,e,f] at t
  exact t

theorem Flow.through (d : Flow P S u A R g) (h : l ≠ k ∨ k.1 ∉ S)
    (n : l ≠ succ k ∨ k.1 ∉ S) (a : g (legPort P k s l false)) :
    g (legPort P k s l true) := by
  by_cases e : lineCell k s l ∈ hits P S
  · exact d.hit e
  have t : BlankAt P S k s l := by
    refine ⟨?_,e⟩
    rintro ⟨w,rfl|rfl⟩
    · exact h.elim (fun f => f rfl) (fun f => f w)
    exact n.elim (fun f => f rfl) (fun f => f w)
  exact (d.runs _ _ _ t).mp a

theorem Flow.reach (d : Flow P S u A R g)
    (m : coord P k s k ≤ coord P k s l)
    (n : coord P k s l < coord P k s (succ k))
    (p : g (legPort P k s l true)) : g (legPort P k s (succ k) false) := by
  refine from_inner (course_order d.x d.y k s) (d.lines k s)
    (course_all d.x d.y _ _ _) (course_all d.x d.y _ _ _) n p ?_
  intro i a b
  apply d.through
  · exact .inl (fun t => (m.trans_lt a).ne (by rw [t]))
  exact .inl (fun t => b.ne (by rw [t]))

theorem Flow.full (d : Flow P S u A R g) (v : 1 < N) (p : Generic P)
    (a : g (legPort P k s k true)) : g (legPort P k s (succ k) false) :=
  d.reach le_rfl (coord_lt v p k s) a

theorem Flow.after_hit (d : Flow P S u A R g) (a : lineCell k s l ∈ hits P S) :
    g (legPort P k s (succ k) false) :=
  d.reach (line_hit a).2.1.le (line_hit a).2.2 (d.hit a)

def Flag (P : Index N → Space) (g : Socket N → Prop) (k) :=
  g (legPort P k false k true)

theorem Flow.turn (d : Flow P S u A R g) (a : k.1 ∈ S) (w : g (legPort P k true (succ k) false)) :
    Flag P g (succ k) := by
  have t := (d.joins (succ k) a).1
  rw [pred_succ] at t
  exact t.mpr w

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
