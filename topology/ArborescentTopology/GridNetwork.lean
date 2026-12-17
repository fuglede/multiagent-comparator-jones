import ArborescentTopology.PairGauss

/-!
# From a rectangular projection to its link and single-component networks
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

abbrev Cell (N : ℕ) := Index N × Index N

def dx (P : Index N → Space) (i) := (P (succ i)).1.1 - (P i).1.1

def dy (P : Index N → Space) (j) := (P j).1.2 - (P (pred j)).1.2

def forward (P : Index N → Space) (a : Cell N) := decide (0 < dx P a.1 * dy P a.2)

def marks (P : Index N → Space) (S : Set Bool) : Cross P S × Bool → Source :=
  visit ∘ sides (fun a : Cross P S => forward P a.val)

def signs (P : Index N → Space) (a : Cell N) :=
  decide (0 < ((P a.1).2 - (P a.2).2) * (dx P a.1 * dy P a.2))

theorem Hit.nondegenerate (h : Hit P i j) : dx P i * dy P j ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr h.1.bounds.2.2.symm) (sub_ne_zero.mpr h.2.bounds.2.2.symm)

theorem Hit.sense (h : Hit P i j) (p : Generic P) :
    signs P (i,j) = !(forward P (i,j) ^^ decide ((P j).2 < (P i).2)) := by
  have t := h.nondegenerate
  have v := (p h.indices.1).2.2
  simp only [signs,forward]
  rcases t.lt_or_gt with a|a <;> rcases v.lt_or_gt with b|b
  · simp [mul_pos_of_neg_of_neg (sub_neg.mpr b) a,not_lt.mpr a.le,not_lt.mpr b.le]
  · simp [not_lt.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr b) a).le,not_lt.mpr a.le,b]
  · simp [not_lt.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr b) a).le,a,not_lt.mpr b.le]
  · simp [mul_pos (sub_pos.mpr b) a,a,b]

theorem marks_side (S : Set Bool) (x : Cross P S × Bool) : (marks P S x).1 ∈ S :=
  (visit_side _).2

theorem marks_inj [NeZero N] (v : 1 < N) (p : Generic P) (S) :
    Function.Injective (marks P S) :=
  (visit_inj v p S).comp (sides _).injective

def upperVisit (P : Index N → Space) (a : Cross P S) (b : Bool) :=
  marks P S (a,b ^^ !(signs P a.val))

theorem upperVisit_side (p : Generic P) (a : Cross P S) (b : Bool) :
    upperVisit P a b = visit (a,b ^^ !(decide ((P a.val.2).2 < (P a.val.1).2))) := by
  have m : Hit P a.val.1 a.val.2 := a.prop.2.2
  change visit (a,(b ^^ !(signs P a.val)) ^^ !(forward P a.val)) = _
  rw [show signs P a.val = _ from m.sense p]
  cases forward P a.val <;> cases decide ((P a.val.2).2 < (P a.val.1).2) <;> simp

theorem upperVisit_order [NeZero N] (v : 1 < N) (p : Generic P) (w : Spacing P d)
    (a : Cross P S) :
    (polygon P d (upperVisit P a false)).1 = point P a.val.1 a.val.2 ∧
    (polygon P d (upperVisit P a true)).1 = point P a.val.1 a.val.2 ∧
    (polygon P d (upperVisit P a true)).2 < (polygon P d (upperVisit P a false)).2 := by
  rw [upperVisit_side p,upperVisit_side p,visit_eq v w,visit_eq v w]
  have k := (p (Hit.indices a.prop.2.2).1).2.2
  rcases k.lt_or_gt with h|h
  · simp [atIndex,not_lt.mpr h.le,h]
  simp [atIndex,h]

variable [NeZero N]

def reading (P : Index N → Space) (S : Set Bool) (c : Cell N → Bool) :=
  gauss S (marks P S) (fun a => c a.val)

theorem reading_one (v : 1 < N) (p : Generic P) (b) (c) : (reading P {b} c).value 1 = 2 :=
  gauss_one (fun i => (marks_side {b} i : _)) (marks_inj v p _) _

def data (v : 1 < N) (p : Generic P) (c : Cell N → Bool) : PairData :=
  ⟨reading P univ c,fun b => reading P {b} c,fun b => reading_one v p b c⟩

def diagram (v : 1 < N) (p : Generic P) := data v p (signs P)

theorem diagram_single (v : 1 < N) (p : Generic P) (b) :
    let z := marks P {b}
    let c := fun a : Cross P {b} => signs P a.val
    Move ((diagram v p).part b) (ofVisits (gaussCycle z c) (gaussSigns c)) ∧
    CircuitOrder.Next (Prod.snd ∘ z ∘ visitNames c) (gaussCycle z c) := by
  have h (i) : (marks P {b} i).1 = b := marks_side {b} i
  let c := fun a : Cross P {b} => signs P a.val
  exact ⟨gauss_knot h c,((order_spec (marks_inj v p {b})).change (visitNames c)).single
    (b := b) (fun _ => h _)⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
