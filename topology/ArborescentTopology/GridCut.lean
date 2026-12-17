import ArborescentTopology.GridTile

/-!
# Which columns meet a cut immediately above or below a row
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

def yBefore (P : Index N → Space) (k l) := decide ((P l).1.2 < (P k).1.2)
def yThrough (P : Index N → Space) (k l) := decide ((P l).1.2 ≤ (P k).1.2)

def lit (S : Set Bool) (f : Index N → Bool) (l) := chosen S l && (f (pred l) ^^ f l)

def bridge (P : Index N → Space) (S : Set Bool) (i j : Index N) (z : Bool)
    (f : Index N → Bool) :=
  step true z (revV P i) (revV P j) (lit S f i) (lit S f j)

theorem through_eq (p : Generic P) (h : k ≠ l) : yThrough P k l = yBefore P k l := by
  simp only [yThrough,yBefore,lt_iff_le_and_ne]
  simp [(p h).2.1.symm]

theorem lit_equal (p : Generic P) (h : ¬here k l) (S : Set Bool) :
    lit S (yBefore P k) l = live P S k l ∧ lit S (yThrough P k) l = live P S k l := by
  have a : k ≠ l := fun e => h (.inl e)
  have b : k ≠ pred l := fun e => h (.inr (by rw [e,succ_pred]))
  rw [lit,lit,through_eq p a,through_eq p b]
  refine and_self_iff.mpr ?_
  rcases (p a).2.1.lt_or_gt with t|t <;> rcases (p b).2.1.lt_or_gt with u|u <;>
    simp [yBefore,live,spanY,withinLeg,t,u,not_lt.mpr t.le,not_lt.mpr u.le]

theorem pred_ne (v : 1 < N) (k : Index N) : pred k ≠ k :=
  fun e => succ_ne v k ((congrArg succ e.symm).trans (succ_pred k))

theorem lit_here (v : 1 < N) (p : Generic P) (h : here k l) (S : Set Bool) :
    lit S (yBefore P k) l = (chosen S k && !(topTurn P k l)) ∧
    lit S (yThrough P k) l = (chosen S k && topTurn P k l) := by
  rcases h with rfl|rfl
  · rcases (p (pred_ne v k)).2.1.lt_or_gt with a|a <;>
      simp [lit,yBefore,yThrough,topTurn,revV,a,a.le,not_lt.mpr a.le,not_le.mpr a]
  have e : chosen S (succ k) = chosen S k := rfl
  have m := (succ_ne v k).symm
  rcases (p m).2.1.lt_or_gt with a|a <;>
    simp [lit,yBefore,yThrough,topTurn,revV,pred_succ,e,m,a,a.le,not_lt.mpr a.le,not_le.mpr a]

theorem bridge_constant (P : Index N → Space) (S : Set Bool) (i j z b) :
    bridge P S i j z (fun _ => b) = .straight := by
  simp [bridge,lit,step]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
