import ArborescentTopology.GridWrap

/-!
# Assigning Gauss edge names to all sockets of the rectangular grid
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

def cutName (w : Edges S (marks P S)) (k : Index N) (s : Bool) (f : Index N → Prop) :=
  if h : k.1 ∈ S ∧ f k ∧ ¬f (succ k) then legName P k s h.1 f else w

def socketName (w : Edges S (marks P S)) : Socket N → Edges S (marks P S)
  | ((k,l),false,t) => cutName w k false (terminal P k false l (backward P k false ^^ t))
  | ((k,l),true,t) =>
    cutName w (pred l) true (terminal P (pred l) true k (backward P (pred l) true ^^ t))

theorem socket_leg (w : Edges S (marks P S)) (k s l out) :
    socketName w (legPort P k s l out) = cutName w k s (terminal P k s l out) := by
  cases s <;> simp [legPort,lineCell,socketName,pred_succ]

theorem cut_congr (v : 1 < N) (p : Generic P) (w : Edges S (marks P S)) (a : f k ↔ t k)
    (b : f (succ k) ↔ t (succ k)) (u : ∀ l, lineCell k s l ∈ hits P S → (f l ↔ t l)) :
    cutName w k s f = cutName w k s t := by
  unfold cutName
  split
  · rename_i h
    rw [dite_eq_left (show k.1 ∈ S ∧ t k ∧ ¬t (succ k) from ⟨h.1,a.mp h.2.1,mt b.mpr h.2.2⟩)]
    exact leg_congr v p _ u
  rename_i h
  rw [dite_eq_right (show ¬(k.1 ∈ S ∧ t k ∧ ¬t (succ k)) by simpa only [a,b] using h)]

theorem socket_start (v : 1 < N) (p : Generic P) (w : Edges S (marks P S))
    (a : k.1 ∈ S) (s) :
    socketName w (legPort P k s k true) = legName P k s a (fun _ => False) := by
  have t := coord_lt v p k s
  rw [socket_leg,cutName,dite_eq_left (show k.1 ∈ S ∧ terminal P k s k true k ∧
    ¬terminal P k s k true (succ k) from ⟨a,.inr ⟨rfl,rfl⟩,by simp [terminal,t.not_gt,t.ne.symm]⟩)]
  apply leg_congr v p
  intro l g
  have u := (line_hit g).2.1
  simp [terminal,u.not_gt,u.ne.symm]

theorem socket_stop (v : 1 < N) (p : Generic P) (w : Edges S (marks P S))
    (a : k.1 ∈ S) (s) :
    socketName w (legPort P k s (succ k) false) = legName P k s a (fun _ => True) := by
  rw [socket_leg,cutName,dite_eq_left (show k.1 ∈ S ∧ terminal P k s (succ k) false k ∧
    ¬terminal P k s (succ k) false (succ k) from ⟨a,.inl (coord_lt v p k s),by simp [terminal]⟩)]
  exact leg_congr v p a fun _ g => iff_true_intro (.inl (line_hit g).2.2)

theorem socket_hit (w : Edges S (marks P S)) (a : lineCell k s l ∈ hits P S) (out) :
    socketName w (legPort P k s l out) =
      legName P k s (line_hit a).1 (terminal P k s l out) := by
  obtain ⟨b,t,u⟩ := line_hit a
  rw [socket_leg,cutName,dite_eq_left (show k.1 ∈ S ∧ terminal P k s l out k ∧
    ¬terminal P k s l out (succ k) from ⟨b,.inl t,by simp [terminal,u.not_gt,u.ne.symm]⟩)]

theorem socket_directed (v : 1 < N) (p : Generic P) (w : Edges S (marks P S)) :
    Directed P S (socketName w) := by
  intro x
  let y := readNames P S x
  have t (out) : markPort x out = legPort P (arcIndex y) y.2 (crossIndex y) out :=
    (cross_port y out).symm
  rw [t,t,socket_hit w (cross_hit y),socket_hit w (cross_hit y)]
  exact leg_directed v p x _

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
