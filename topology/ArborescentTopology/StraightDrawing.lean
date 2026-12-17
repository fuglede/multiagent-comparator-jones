import ArborescentTopology.MarkReading

/-!
# Local planar hypotheses for reading a projected link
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

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {N : ℕ} {P : Index N → Space} {i j : Index N}

variable {D : Plan α} {e : α ≃ Cross P univ}

/-- Strict travel in a single coordinate, with the indicated direction. -/
def Travels (g : ℝ → ℝ) (r : ℝ) (b : Bool) :=
  if b then StrictMonoOn g (Ioo (-r) r) else StrictAntiOn g (Ioo (-r) r)

def alongAxis (G : Source → Space) (x : Source) (s : Axis) (t : ℝ) := s.get (G (shift x t))

def LocalOrder (G : Source → Space) :=
  ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ b, Travels (alongAxis G x .x) r b ∨ Travels (alongAxis G x .y) r b

structure Straight (G : Source → Space) (D : Plan α) (k : α) (r : ℝ) : Prop where
  east : Travels (alongAxis G (D.atMark (k,false)) .x) r (D.east k)
  north : Travels (alongAxis G (D.atMark (k,true)) .y) r (D.north k)
  row : ∀ t ∈ Ioo (-r) r, (G (shift (D.atMark (k,false)) t)).1.2 =
    (G (D.atMark (k,true))).1.2
  column : ∀ t ∈ Ioo (-r) r, (G (shift (D.atMark (k,true)) t)).1.1 =
    (G (D.atMark (k,false))).1.1
  depth : ∀ u ∈ Ioo (-r) r, ∀ v ∈ Ioo (-r) r,
    let g := (G (shift (D.atMark (k,false)) u)).2
    let h := (G (shift (D.atMark (k,true)) v)).2
    g ≠ h ∧ D.over k = decide (h < g)

structure Drawn (G : Source → Space) (D : Plan α) : Prop where
  cont : Continuous G
  regular : LocalOrder G
  charts : ∀ k, ∃ r : ℝ, 0 < r ∧ Straight G D k r
  fibers : ∀ x y, (G x).1 = (G y).1 → x = y ∨
    ∃ k, (x = D.atMark (k,false) ∧ y = D.atMark (k,true)) ∨
      (x = D.atMark (k,true) ∧ y = D.atMark (k,false))

def WeakHit (G : Source → Space) (x y : Source) (r : ℝ) :=
  (G y).1.1 ∈ uIcc (G x).1.1 (G (shift x r)).1.1 ∧
  (G x).1.2 ∈ uIcc (G (shift y (-r))).1.2 (G y).1.2

def Spans (D : Plan α) (k : α) (x y : Source) (r : ℝ) :=
  OnStep x (D.atMark (k,false)) r ∧ OnStep (shift y (-r)) (D.atMark (k,true)) r

theorem spans_iff [NeZero N] {k : α} : Captures D s k i j ↔
    Spans D k (sampleAt s i) (sampleAt s j) (width N) := by
  rw [Captures,Spans,sample_previous]

theorem alongAxis_zero (G : Source → Space) (x) (s) : alongAxis G x s 0 = s.get (G x) := by
  rw [alongAxis,shift_zero]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
