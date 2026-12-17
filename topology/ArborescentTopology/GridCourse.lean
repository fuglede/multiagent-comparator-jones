import ArborescentTopology.GridSocketRuns

/-!
# Reading the wires in either direction along a sorted list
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

theorem thread_stop {α : Type} (e : α → Bool → ι) (a b : ι) (L : List α) (j) :
    Strip.thread e b a (L ++ [j]) =
      Strip.thread e (e j false) a L ++ [.wire (e j true) b] := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih => simp only [List.cons_append,Strip.thread,ih,List.append_assoc]

theorem thread_reverse {α : Type} (e : α → Bool → ι) (a b : ι) (L : List α)
    {β : Type} (g : ι → β) :
    Tied (Strip.thread (fun i t => e i (!t)) a b L.reverse) g ↔
      Tied (Strip.thread e b a L) g := by
  induction L generalizing a with
  | nil => rw [List.reverse_nil,Strip.thread,Strip.thread,Tied.one,Tied.one,eq_comm]
  | cons i L ih =>
    rw [List.reverse_cons,thread_stop,Tied.append,Tied.one,Strip.thread,Tied.append,Tied.one]
    exact (and_congr (ih (e i true)) eq_comm).trans and_comm

def course (P : Index N → Space) (A R : List (Index N)) (k s) :=
  let L := if s then R else A
  if backward P k s then L.reverse else L

theorem course_all (a : Sorted P .x A) (t : Sorted P .y R) (k s l) :
    l ∈ course P A R k s := by
  simp [course]
  split <;> split <;> simp [a.all,t.all]

theorem course_order (a : Sorted P .x A) (t : Sorted P .y R) (k s) :
    (course P A R k s).Pairwise fun i j => coord P k s i < coord P k s j := by
  have g : (if s then R else A).Pairwise fun i j => ordinate P s i < ordinate P s j := by
    cases s
    · exact a.order
    exact t.order
  by_cases e : backward P k s
  · simpa only [course,e,ite_true,coord,neg_lt_neg_iff,List.pairwise_reverse] using g
  simpa only [course,e,Bool.false_eq_true,ite_false,coord] using g

variable {g : Socket N → ι} {u : Socket N}

def Lines (P : Index N → Space) (u : Socket N) (A R : List (Index N)) (g : Socket N → ι) :=
  ∀ k s, Tied (Strip.thread (legPort P k s) u u (course P A R k s)) g

theorem tied_course (P : Index N → Space) (A R) (g : Socket N → ι) (u) :
    Lines P u A R g ↔
      (∀ k, Tied (Strip.thread (hor k) u u A) g) ∧ (∀ l, Tied (Strip.thread (ver l) u u R) g) := by
  have h (k) : Tied (Strip.thread (legPort P k false) u u (course P A R k false)) g ↔
      Tied (Strip.thread (hor k) u u A) g := by
    have e : legPort P k false = fun l out => hor k l (backward P k false ^^ out) := rfl
    rw [e]
    cases t : backward P k false
    · simp [course,t]
    simp only [course,t,ite_true,Bool.false_eq_true,ite_false,Bool.true_xor]
    exact thread_reverse _ _ _ _ _
  have v (l) : Tied (Strip.thread (legPort P (pred l) true) u u (course P A R (pred l) true)) g ↔
      Tied (Strip.thread (ver l) u u R) g := by
    have e : legPort P (pred l) true = fun k out => ver l k (revV P l ^^ out) :=
      funext fun _ => funext fun _ => port_ver ..
    rw [e]
    cases t : revV P l
    · simp [course,back_ver,t]
    simp only [course,back_ver,t,ite_true,Bool.true_xor]
    exact thread_reverse _ _ _ _ _
  constructor
  · exact fun a => ⟨fun _ => (h _).mp (a _ _),fun _ => (v _).mp (a _ _)⟩
  rintro ⟨a,b⟩ k (_|_)
  · exact (h _).mpr (a _)
  simpa only [pred_succ] using (v (succ k)).mpr (b _)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
