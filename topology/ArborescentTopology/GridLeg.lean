import ArborescentTopology.LastOrder

/-!
# Putting each grid leg in the direction of traversal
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

def ordinate (P : Index N → Space) (s : Bool) (l) :=
  if s then (P l).1.2 else (P l).1.1

def backward (P : Index N → Space) (k) (s : Bool) :=
  decide (ordinate P s (succ k) < ordinate P s k)

def coord (P : Index N → Space) (k) (s : Bool) (l) :=
  if backward P k s then -(ordinate P s l) else ordinate P s l

def lineCell (k : Index N) (s : Bool) (l : Index N) : Cell N :=
  if s then (l,succ k) else (k,l)

def legPort (P : Index N → Space) (k : Index N) (s : Bool) (l : Index N) (out : Bool) : Socket N :=
  (lineCell k s l,s,backward P k s ^^ out)

theorem port_hor (P : Index N → Space) (k l out) :
    legPort P k false l out = hor k l (revH P k ^^ out) := rfl

theorem back_ver (P : Index N → Space) (l) :
    backward P (pred l) true = revV P l := by
  simp [backward,ordinate,succ_pred,revV]

theorem port_ver (P : Index N → Space) (k l out) :
    legPort P (pred l) true k out = ver l k (revV P l ^^ out) := by
  rw [legPort,back_ver,lineCell,succ_pred]
  rfl

theorem port_all (P : Index N → Space) (u : Socket N) :
    ∃ k s l out, legPort P k s l out = u := by
  obtain ⟨⟨k,l⟩,_|_,t⟩ := u
  · exact ⟨k,false,l,revH P k ^^ t,by rw [port_hor];simp [hor]⟩
  exact ⟨pred l,true,k,revV P l ^^ t,by rw [port_ver];simp [ver]⟩

theorem ordinate_inj (p : Generic P) (s) : Function.Injective (ordinate P s) := by
  cases s
  · exact axis_generic.mp p .x
  exact axis_generic.mp p .y

theorem coord_inj (p : Generic P) (k s) : Function.Injective (coord P k s) := by
  intro i j e
  apply ordinate_inj p s
  unfold coord at e
  split at e
  · exact neg_injective e
  exact e

theorem coord_lt (v : 1 < N) (p : Generic P) (k s) :
    coord P k s k < coord P k s (succ k) := by
  unfold coord backward
  rcases ((ordinate_inj p s).ne (succ_ne v k)).lt_or_gt with t|t <;> simp [t,t.not_gt]

theorem coord_inside (a : withinLeg (ordinate P s k) (ordinate P s (succ k)) (ordinate P s l)) :
    coord P k s k < coord P k s l ∧ coord P k s l < coord P k s (succ k) := by
  rcases a with ⟨t,w⟩|⟨t,w⟩
  · simp [coord,backward,(t.trans w).not_gt,t,w]
  simp [coord,backward,t.trans w,t,w]

theorem line_hit (a : lineCell k s l ∈ hits P S) :
    k.1 ∈ S ∧ coord P k s k < coord P k s l ∧ coord P k s l < coord P k s (succ k) := by
  cases s
  · exact ⟨a.1,coord_inside a.2.2.1⟩
  refine ⟨a.2.1,coord_inside ?_⟩
  have t := a.2.2.2
  simpa only [lineCell,ite_true,pred_succ,ordinate] using t

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
