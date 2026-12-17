import ArborescentTopology.TurnVisits

/-!
# Quarter-turn symmetry of the entire network including endpoint attachments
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

variable {s : Axis} {C : Index N → Space} {ρ : ℝ} {n : ℕ} {k l : Index N}

theorem turn_pair (i j k l : Index N) :
    Paired (rev i) (rev j) (rev k) (rev l) ↔ Paired i j k l := by
  simp [Paired]

theorem turn_align (p : Generic P) (m : i ≠ j) (h : Hit P k l) :
    alignRows P i j (k,l) = alignColumns (rotate P) (rev i) (rev j) (rev l,rev k) := by
  simp only [alignRows,alignColumns,← rev_pred,turn_pair,rotate_sign,rotated]
  rw [show Paired i j (pred l) k = Paired i j k (pred l) from propext ⟨Paired.flip,Paired.flip⟩]
  split
  · rename_i u
    have d := (p (u.ne m)).2.2
    rw [sense,sense,h.rotate_direction]
    rcases d.lt_or_gt with a|a <;> cases forward P (k,l) <;> simp [a,not_lt.mpr a.le]
  rfl

variable [NeZero N] {c r : Cell N → Bool}

theorem turn_reading (v : 1 < N) (p : Generic P) (S : Set Bool)
    (w : ∀ i j, Hit P i j → c (i,j) = r (rev j,rev i)) :
    Move (reading P S c) (reading (rotate P) S r) := by
  have b : SameOrder (rewind ∘ marks P S) (marks (rotate P) S ∘ label (turnNames P S)) := by
    rw [turn_marks]
    exact ⟨fun _ => rfl,fun _ _ _ _ _ => Iff.rfl⟩
  exact Move.trans (gauss_reverse S (marks_inj v p S) (fun a => c a.val))
    (gauss_move S b (rewind_inj.comp (marks_inj v p S)) (marks_inj v p.rotate S)
      (c := fun a : Cross P S => c a.val) (r := fun a : Cross (rotate P) S => r a.val)
      (fun a => w _ _ a.prop.2.2))

theorem turn_data (v : 1 < N) (p : Generic P)
    (w : ∀ i j, Hit P i j → c (i,j) = r (rev j,rev i)) :
    Together (data v p c) (data v p.rotate r) :=
  ⟨turn_reading v p _ w,fun i => turn_reading v p {i} w⟩

theorem turn_attachments (v : 1 < N) (p : Generic P) (m : i ≠ j) :
    Together (data v p (alignRows P i j))
      (data v p.rotate (alignColumns (rotate P) (rev i) (rev j))) :=
  turn_data v p fun _ _ => turn_align p m

theorem turn_diagram (v : 1 < N) (p : Generic P) :
    Together (diagram v p) (diagram v p.rotate) :=
  turn_data v p fun i j _ => (rotate_sign P i j).symm

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
