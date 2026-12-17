import ArborescentTopology.GridCourse

/-!
# The canonical labeling solves every wire equation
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

variable {g : Socket N → ι} {u : Socket N}

theorem board_tied (v : 1 < N) (a : Sorted P .x A) (t : Sorted P .y R) :
    Tied (board P S o (.refl _) u A R) g ↔ Lines P u A R g ∧ Joins P S g ∧ Runs P S g := by
  simp only [board,rails,drawLine,Tied.append,Tied.flat,Equiv.refl_apply,a.all,t.all,forall_const,
    tied_course,← tied_tiles (o:=o) v]
  exact ⟨fun h => ⟨⟨fun i => (h.1 i).1,h.2⟩,fun i => (h.1 i).2⟩,
    fun h => ⟨fun i => ⟨h.1.1 i,h.2 i⟩,h.1.2⟩⟩

theorem terminal_cut (a : (i :: R).Pairwise fun x y => coord P k s x < coord P k s y)
    (t : ∀ l ∈ i :: R, ∀ j ∉ i :: R, coord P k s j < coord P k s l) :
    (terminal P k s i false = fun l => l ∉ i :: R) ∧ (terminal P k s i true = fun l => l ∉ R) ∧
      ∀ l ∈ R, ∀ j ∉ R, coord P k s j < coord P k s l := by
  have b := (List.pairwise_cons.mp a).1
  have h (l) (q : l ≠ i) (x : l ∉ R) := t i (.head _) l (by simp [q,x])
  refine ⟨?_,?_,?_⟩
  · funext l
    by_cases q : l = i
    · simp [q,terminal]
    by_cases x : l ∈ R
    · simp [terminal,x,(b _ x).not_gt]
    simp [q,x,terminal,h _ q x]
  · funext l
    by_cases x : l ∈ R
    · simp [terminal,x,(b _ x).not_gt,(b _ x).ne.symm]
    by_cases q : l = i
    · exact propext (iff_of_true (.inr ⟨rfl,by rw [q]⟩) x)
    exact propext (iff_of_true (.inl (h l q x)) x)
  intro l m j w
  by_cases q : j = i
  · exact q.symm ▸ b _ m
  exact (h _ q w).trans (b _ m)

variable [NeZero N] {w : Edges S (marks P S)}

theorem socket_line_aux (a : R.Pairwise fun x y => coord P k s x < coord P k s y)
    (t : ∀ l ∈ R, ∀ j ∉ R, coord P k s j < coord P k s l)
    (c : socketName w u = cutName w k s (fun l => l ∉ R)) {b : Socket N}
    (h : socketName w b = w) :
    Tied (Strip.thread (legPort P k s) b u R) (socketName w) := by
  induction R generalizing u with
  | nil =>
    rw [Strip.thread,Tied.one,c,h]
    simp [cutName]
  | cons i R ih =>
    obtain ⟨l,r,g⟩ := terminal_cut a t
    rw [Strip.thread,Tied.append,Tied.one,c,socket_leg,l]
    exact ⟨rfl,ih (List.pairwise_cons.mp a).2 g (by rw [socket_leg,r])⟩

theorem socket_tied (v : 1 < N) (p : Generic P) (a : Sorted P .x A) (t : Sorted P .y R)
    (r : l.1 ∈ S) (o) :
    Tied (board P S o (.refl _) (anchor P l) A R) (socketName (anchorName P (l:=l) r)) := by
  refine (board_tied v a t).mpr ⟨?_,socket_joins v p _,socket_runs v p _⟩
  intro k s
  refine socket_line_aux (course_order a t k s) ?_ ?_ (socket_anchor v p r _)
  · exact fun _ _ _ m => (m (course_all a t k s _)).elim
  rw [socket_anchor v p r]
  simp [cutName,course_all a t]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
