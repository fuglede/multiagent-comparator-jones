import ArborescentTopology.GridLeg

/-!
# Testing whether a visit precedes a cut on an oriented leg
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

def crossIndex (x : Cross P S × Bool) :=
  if x.2 then x.1.val.1 else x.1.val.2

def terminal (P : Index N → Space) (k) (s : Bool) (l) (out : Bool) :=
  fun i => coord P k s i < coord P k s l ∨ out = true ∧ coord P k s i = coord P k s l

def prefixAt (k : Index N) (s : Bool) (f : Index N → Prop) (x : Cross P S × Bool) :=
  (arcIndex x).2.val < k.2.val ∨ arcIndex x = k ∧
    ((x.2 = false ∧ s = true) ∨ (x.2 = s ∧ f (crossIndex x)))

variable {x y : Cross P S × Bool}

theorem arc_first (x : Cross P S × Bool) : (arcIndex x).1 = (visit x).1 := by
  rw [visit_piece]
  rfl

theorem cross_cell (x : Cross P S × Bool) :
    lineCell (arcIndex x) x.2 (crossIndex x) = x.1.val := by
  rcases x with ⟨⟨⟨k,l⟩,a⟩,_|_⟩
  · rfl
  simp [lineCell,arcIndex,crossIndex,succ_pred]

theorem cross_hit (x : Cross P S × Bool) :
    lineCell (arcIndex x) x.2 (crossIndex x) ∈ hits P S := (cross_cell x).symm ▸ x.1.prop

theorem cross_port (x : Cross P S × Bool) (out) :
    legPort P (arcIndex x) x.2 (crossIndex x) out = visitPort x out := by
  rcases x with ⟨⟨⟨k,l⟩,a⟩,_|_⟩
  · rfl
  exact port_ver ..

theorem moment_order (h : arcIndex x = arcIndex y) (out : Bool) :
    (x.2 = false ∧ y.2 = true ∨ x.2 = y.2 ∧
      terminal P (arcIndex y) y.2 (crossIndex y) out (crossIndex x)) ↔
      (moment x < moment y ∨ out = true ∧ moment x = moment y) := by
  rcases x with ⟨⟨⟨i,j⟩,p⟩,_|_⟩ <;> rcases y with ⟨⟨⟨k,l⟩,q⟩,_|_⟩
  · change i = k at h
    subst i
    have e : early p.2.2.1 = early q.2.2.1 ↔ (P j).1.1 = (P l).1.1 := by
      rw [le_antisymm_iff,le_antisymm_iff (a:=(P j).1.1),← not_lt,← not_lt,← not_lt,← not_lt,
        early_lt_early,early_lt_early]
      split <;> tauto
    rcases p.2.2.1.bounds.2.2.lt_or_gt with t|t <;>
      simp [terminal,coord,backward,ordinate,arcIndex,crossIndex,moment,early_lt_early,e,t,t.not_gt]
  · exact iff_of_true (.inl ⟨rfl,rfl⟩) (.inl (early_lt_late _ _))
  · have t := early_lt_late q.2.2.1 p.2.2.2
    simp [moment,t.not_gt,t.ne.symm]
  change pred j = pred l at h
  have g : j = l := by simpa only [succ_pred] using congrArg succ h
  subst j
  have e : late p.2.2.2 = late q.2.2.2 ↔ (P i).1.2 = (P k).1.2 := by
    rw [le_antisymm_iff,le_antisymm_iff (a:=(P i).1.2),← not_lt,← not_lt,← not_lt,← not_lt,
      late_lt_late,late_lt_late]
    split <;> tauto
  rcases p.2.2.2.bounds.2.2.lt_or_gt with t|t <;>
    simp [terminal,coord,backward,ordinate,arcIndex,crossIndex,moment,late_lt_late,e,t,t.not_gt,
      succ_pred]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
