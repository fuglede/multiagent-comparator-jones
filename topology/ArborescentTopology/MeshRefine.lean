import ArborescentTopology.MeshHeads

/-!
# Separated blocks with each short row directed towards the next block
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

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {M N : ℕ} [NeZero M] [NeZero N] {P : Index M → Space} {Q : Index N → Space}
    {f : Index N → Index M} {i j : Index N} {k l : Index M}

variable {h : Blocks f} {s : Axis}

structure Refines (h : Blocks f) (P : Index M → Space) (Q : Index N → Space) : Prop where
  start : Generic P
  finish : Generic Q
  separate : ∀ s : Axis, ∀ i j, s.get (P (f i)) < s.get (P (f j)) → s.get (Q i) < s.get (Q j)
  row : ∀ i j, f i = f j → i.2.val < j.2.val →
    ((Q i).1.1 < (Q j).1.1 ↔ (P (f i)).1.1 < (P (succ (f i))).1.1)

namespace Refines

omit [NeZero M] [NeZero N] in
theorem order (t : Refines h P Q) (s : Axis) (e : f i ≠ f j) :
    s.get (Q i) < s.get (Q j) ↔ s.get (P (f i)) < s.get (P (f j)) := by
  refine ⟨fun u => ?_,t.separate s i j⟩
  have a : s.get (P (f i)) ≠ s.get (P (f j)) := (axis_generic.mp t.start s).ne e
  exact a.lt_or_gt.resolve_right (fun g => u.not_gt (t.separate s _ _ g))

omit [NeZero M] [NeZero N] in
theorem leg {k : Index N} (t : Refines h P Q) (s : Axis)
    (a : f i ≠ f k) (b : f j ≠ f k) :
    withinLeg (s.get (Q i)) (s.get (Q j)) (s.get (Q k)) ↔
      withinLeg (s.get (P (f i))) (s.get (P (f j))) (s.get (P (f k))) := by
  rw [withinLeg,withinLeg,t.order s a,t.order s b,t.order s a.symm,t.order s b.symm]

omit [NeZero M] [NeZero N] in
theorem separated {k : Index N} (t : Refines h P Q) (s : Axis)
    (a : f i = f j) (b : withinLeg (s.get (Q i)) (s.get (Q j)) (s.get (Q k))) : f i = f k := by
  by_contra e
  have d := (t.leg s e (by rwa [← a])).mp b
  rw [a] at d
  exact d.bounds.2.2 rfl

theorem row_direction (t : Refines h P Q) (i) :
    (Q i).1.1 < (Q (succ i)).1.1 ↔ (P (f i)).1.1 < (P (succ (f i))).1.1 := by
  by_cases a : f i = f (succ i)
  · exact t.row _ _ a (by rw [h.unwrap a];omega)
  have w := t.order .x a
  rw [h.next a] at w
  exact w

theorem row_gap (t : Refines h P Q) (a : f i = f j)
    (b : withinLeg (Q i).1.1 (Q (succ i)).1.1 (Q j).1.1) : i.2.val < j.2.val := by
  by_contra u
  have e : j.1 = i.1 := by rw [← h.strand,← h.strand,a]
  have k := (le_of_not_gt u).lt_of_ne (fun v =>
    b.bounds.1 (by rw [show j = i from Prod.ext e (ZMod.val_injective _ v)]))
  have g := t.row _ _ a.symm k
  rw [← a,← t.row_direction] at g
  rcases b with ⟨l,r⟩|⟨l,r⟩
  · exact l.not_gt (g.mpr (l.trans r))
  exact (l.trans r).not_gt (g.mp r)

end Refines

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
