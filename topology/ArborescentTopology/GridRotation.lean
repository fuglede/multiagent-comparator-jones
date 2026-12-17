import ArborescentTopology.GaussReverse

/-!
# A quarter-turn and reversal of both cyclic index sets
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

def rev : Equiv.Perm (Index N) :=
  { toFun := fun i => (i.1,-i.2)
    invFun := fun i => (i.1,-i.2)
    left_inv := fun i => by simp
    right_inv := fun i => by simp }

theorem rev_rev (i : Index N) : rev (rev i) = i := rev.symm_apply_apply _

theorem rev_succ (i : Index N) : rev (succ i) = pred (rev i) := by
  simp [rev,succ,pred,add,add_comm]

theorem rev_pred (i : Index N) : rev (pred i) = succ (rev i) := by
  simp [rev,succ,pred,add,add_comm]

theorem rev_loc [NeZero N] (i : Index N) : loc (rev i) = rewind (loc i) := by
  rw [loc_eq _ (-(i.2.val : ℤ)) (by simp [rev])]
  simp [loc,rewind,rev,phase]

theorem rev_piece [NeZero N] (i : Index N) (t : I) :
    piece (rev (succ i)) (σ t) = rewind (piece i t) := by
  rw [piece,rev_loc,← piece_one]
  simp [piece,shift,rewind,coe_symm_eq,phase,add_mul,sub_eq_add_neg,add_assoc,add_comm]

def rotate (P : Index N → Space) (i : Index N) : Space :=
  ((-(P (rev i)).1.2,(P (rev i)).1.1),(P (rev i)).2)

theorem rotated (P : Index N → Space) (i) :
    rotate P (rev i) = ((-(P i).1.2,(P i).1.1),(P i).2) := by rw [rotate,rev_rev]

theorem Generic.rotate (p : Generic P) : Generic (Sampling.rotate P) := by
  intro i j k
  have t := p (rev.injective.ne k)
  exact ⟨neg_injective.ne t.2.1,t.1,t.2.2⟩

def turn : Equiv.Perm (Cell N) :=
  { toFun := fun a => (rev a.2,rev a.1)
    invFun := fun a => (rev a.2,rev a.1)
    left_inv := fun i => by simp [rev_rev]
    right_inv := fun i => by simp [rev_rev] }

theorem rotate_hit (P : Index N → Space) (i j) : Hit (rotate P) (rev j) (rev i) ↔ Hit P i j := by
  simp only [Hit,← rev_succ,← rev_pred,rotated,withinLeg,neg_lt_neg_iff]
  tauto

def turnNames (P : Index N → Space) (S : Set Bool) : Cross P S ≃ Cross (rotate P) S :=
  Equiv.subtypeEquiv turn (by
    rintro ⟨i,j⟩
    change i.1 ∈ S ∧ j.1 ∈ S ∧ Hit P i j ↔ j.1 ∈ S ∧ i.1 ∈ S ∧ Hit (rotate P) (rev j) (rev i)
    rw [rotate_hit]
    tauto)

theorem rotate_dx (P : Index N → Space) (i) : dx (rotate P) (rev i) = dy P i := by
  rw [dx,← rev_pred,rotated,rotated,dy]
  ring

theorem rotate_dy (P : Index N → Space) (i) : dy (rotate P) (rev i) = -dx P i := by
  rw [dy,← rev_succ,rotated,rotated,dx]
  ring

theorem rotate_sign (P : Index N → Space) (i j) :
    signs (rotate P) (rev j,rev i) = signs P (i,j) := by
  simp only [signs,rotated,rotate_dx,rotate_dy]
  congr 2
  ring

theorem Hit.rotate_direction (h : Hit P i j) :
    forward (rotate P) (rev j,rev i) = !(forward P (i,j)) := by
  simp only [forward,rotate_dx,rotate_dy,mul_comm (dy P j)]
  rcases h.nondegenerate.lt_or_gt with a|a
  · simp [a,not_lt.mpr a.le]
  simp [a,not_lt.mpr a.le]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
