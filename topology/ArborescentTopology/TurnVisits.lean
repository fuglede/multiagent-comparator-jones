import ArborescentTopology.GridRotation

/-!
# The reversed crossing parameters of a quarter-turned grid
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

theorem late_of_early {x y a b r w : ℝ} (p : withinLeg x y a) (q : withinLeg b r w)
    (u : b = y) (v : r = x) (t : w = a) : late q = σ (early p) := by
  subst b r w
  have g : legTime q = 1-legTime p := by
    apply along_inj q.bounds.2.2
    rw [(legTime_spec q).2]
    have h := (legTime_spec p).2
    unfold along at h ⊢
    linarith
  apply Subtype.ext
  rw [coe_symm_eq]
  change (1+legTime q)/2 = 1-legTime p/2
  rw [g]
  ring

theorem early_of_late {x y a b r w : ℝ} (p : withinLeg x y a) (q : withinLeg b r w)
    (u : b = -y) (v : r = -x) (t : w = -a) : early q = σ (late p) := by
  subst b r w
  have g : legTime q = 1-legTime p := by
    apply along_inj q.bounds.2.2
    rw [(legTime_spec q).2]
    have h := (legTime_spec p).2
    unfold along at h ⊢
    linarith
  apply Subtype.ext
  rw [coe_symm_eq]
  change legTime q/2 = 1-(1+legTime p)/2
  rw [g]
  ring

variable [NeZero N]

theorem turn_early (h : Hit P i j) (q : Hit (rotate P) (rev j) (rev i)) :
    piece (pred (rev i)) (late q.2) = rewind (piece i (early h.1)) := by
  have m : late q.2 = σ (early h.1) :=
    late_of_early _ _ (by rw [← rev_succ,rotated]) (by rw [rotated]) (by rw [rotated])
  rw [m,← rev_succ,rev_piece]

theorem turn_late (h : Hit P i j) (q : Hit (rotate P) (rev j) (rev i)) :
    piece (rev j) (early q.1) = rewind (piece (pred j) (late h.2)) := by
  have m : early q.1 = σ (late h.2) :=
    early_of_late _ _ (by rw [rotated]) (by rw [← rev_pred,rotated]) (by rw [rotated])
  rw [m,← rev_piece,succ_pred]

theorem turn_visit (a : Cross P S) (b : Bool) :
    visit (turnNames P S a,!b) = rewind (visit (a,b)) := by
  have h : Hit P a.val.1 a.val.2 := a.prop.2.2
  have q : Hit (rotate P) (rev a.val.2) (rev a.val.1) := (turnNames P S a).prop.2.2
  cases b
  · exact turn_early h q
  exact turn_late h q

theorem turn_marks (P : Index N → Space) (S : Set Bool) :
    marks (rotate P) S ∘ label (turnNames P S) = rewind ∘ marks P S := by
  funext v
  obtain ⟨a,b⟩ := v
  have h : Hit P a.val.1 a.val.2 := a.prop.2.2
  change visit (turnNames P S a,b ^^ !(forward (rotate P) (rev a.val.2,rev a.val.1))) =
    rewind (visit (a,b ^^ !(forward P a.val)))
  rw [show forward (rotate P) (rev a.val.2,rev a.val.1) = !(forward P a.val)
    from h.rotate_direction,← turn_visit]
  cases forward P a.val <;> cases b <;> rfl

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
