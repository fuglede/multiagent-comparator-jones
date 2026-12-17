import ArborescentTopology.MarkRestrict

/-!
# Shifting a uniform mesh away from all marked points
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

def sampleAt (s : ℝ) (i : Index N) := shift (loc i) s

def Misses (m : α → Source) (N : ℕ) (s : ℝ) :=
  ∀ (i : Index N) a, sampleAt s i ≠ m a

def OnStep (x y : Source) (r : ℝ) := ∃ t ∈ Ioo (0:ℝ) r, shift x t = y

theorem OnStep.undo (t : OnStep a d r) : ∃ v ∈ Ioo (0:ℝ) r, shift d (-v) = a := by
  obtain ⟨v,u,rfl⟩ := t
  exact ⟨v,u,by rw [shift_twice,add_neg_cancel,shift_zero]⟩

theorem OnStep.arc (h : OnStep a d r) : d ∈ Sampling.arc a r := by
  obtain ⟨v,t,rfl⟩ := h
  exact ⟨v,⟨by linarith [t.1,t.2],t.2.le⟩,rfl⟩

theorem sample_inj (s : ℝ) (N) [NeZero N] : Function.Injective (sampleAt (N:=N) s) := by
  intro i j e
  apply loc_injective
  simpa only [sampleAt,shift_twice,add_neg_cancel,shift_zero] using
    congrArg (fun z => shift z (-s)) e

variable [NeZero N]

theorem mesh_misses [Finite α] (m : α → Source) (N) [NeZero N] (t : 0 < r) (u : r < 1) :
    ∃ s ∈ Ioo (0:ℝ) r, Misses m N s := by
  let V := fun i : Index N => Ioo (0:ℝ) r ∩ (shift (loc i) ⁻¹' range m)
  have f (i) : (V i).Finite := by
    refine Set.Finite.of_finite_image (s:=V i) (f:=shift (loc i)) ((finite_range m).subset ?_) ?_
    · rintro _ ⟨x,b,rfl⟩
      exact b.2
    intro x g y d e
    exact arc_injective (loc i) u ⟨by linarith [g.1.1],g.1.2.le⟩ ⟨by linarith [d.1.1],d.1.2.le⟩ e
  obtain ⟨s,a,b⟩ := (Ioo_infinite t).exists_notMem_finite (finite_iUnion f)
  exact ⟨s,a,fun i j e => b (mem_iUnion.mpr ⟨i,a,j,e.symm⟩)⟩

theorem sample_next (s) (i : Index N) :
    sampleAt s (succ i) = shift (sampleAt s i) (width N) := by
  simp [sampleAt,succ,loc_add,shift_twice,add_comm]

theorem sample_previous (s) (i : Index N) :
    sampleAt s (pred i) = shift (sampleAt s i) (-width N) := by
  simp [sampleAt,pred,loc_add,shift_twice,add_comm]

theorem Misses.covers (w : Misses m N s) (a) : ∃ i : Index N, OnStep (sampleAt s i) (m a) (width N) := by
  obtain ⟨i,t,u,e⟩ := mesh_exists N (shift (m a) (-s))
  have g : shift (sampleAt s i) t = m a := by
    rw [sampleAt,shift_twice,add_comm,← shift_twice,e,shift_twice,neg_add_cancel,shift_zero]
  exact ⟨i,t,⟨u.1.lt_of_ne (by rintro rfl;rw [shift_zero] at g;exact w i a g),u.2⟩,g⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
