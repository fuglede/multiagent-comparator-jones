import ArborescentTopology.StraightExclude

/-!
# A pair of short steps meeting in a crossing chart must straddle both marked points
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

variable {x y : Source} {u v w t : ℝ} {k : α}

def OffMarks (D : Plan α) (x y : Source) (t : ℝ) :=
  ∀ a, x ≠ D.atMark a ∧ shift x t ≠ D.atMark a ∧ y ≠ D.atMark a ∧ shift y (-t) ≠ D.atMark a

theorem Misses.off [NeZero N] (g : Misses D.atMark N s) (i j : Index N) :
    OffMarks D (sampleAt s i) (sampleAt s j) (width N) := by
  intro a
  rw [← sample_next,← sample_previous]
  exact ⟨g _ _,g _ _,g _ _,g _ _⟩

theorem step_across (p : u ≤ 0) (q : 0 ≤ u+t) (h : shift x u ≠ x)
    (w : shift (shift x u) t ≠ x) : OnStep (shift x u) x t := by
  have a : u ≠ 0 := fun e => h (by rw [e,shift_zero])
  have b : u+t ≠ 0 := fun e => w (by rw [shift_twice,e,shift_zero])
  exact ⟨-u,⟨by linarith [p.lt_of_ne a],by linarith [q.lt_of_ne b.symm]⟩,
    by rw [shift_twice,add_neg_cancel,shift_zero]⟩

theorem Straight.captures (g : Straight G D k r) (a : x ∈ inside (D.atMark (k,false)) (r/2))
    (d : y ∈ inside (D.atMark (k,true)) (r/2)) (c : t ∈ Ioo 0 (r/2))
    (w : WeakHit G x y t) (m : OffMarks D x y t) : Spans D k x y t := by
  obtain ⟨u,h,rfl⟩ := a
  obtain ⟨v,l,rfl⟩ := d
  have i := inner_times h c
  have j := inner_times l c
  have o : 0 ∈ Ioo (-r) r := by constructor <;> linarith [c.1,c.2]
  have e := w.1
  have f := w.2
  rw [shift_twice,g.column _ j.1] at e
  rw [shift_twice,g.row _ i.1] at f
  have p := g.east.between i.1 i.2.1 o (by linarith [c.1]) (by rw [alongAxis_zero];exact e)
  have q := g.north.between j.2.2 j.1 o (by linarith [c.1]) (by rw [alongAxis_zero];exact f)
  refine ⟨step_across p.1 p.2 (m _).1 (m _).2.1,?_⟩
  rw [shift_twice]
  apply step_across q.1 (by linarith [q.2])
  · rw [← shift_twice]
    exact (m _).2.2.2
  rw [shift_twice,neg_add_cancel_right]
  exact (m _).2.2.1

def StepTest (G : Source → Space) (D : Plan α) (x y : Source) (t : ℝ) :=
  OffMarks D x y t → ¬ ForwardStep x y t → WeakHit G x y t → ∃ k, Spans D k x y t

theorem Straight.test (g : Straight G D k r) (a : x ∈ inside (D.atMark (k,false)) (r/2))
    (d : y ∈ inside (D.atMark (k,true)) (r/2)) (c : t ∈ Ioo 0 (r/2)) :
    StepTest G D x y t := fun m _ w => ⟨k,g.captures a d c w m⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
