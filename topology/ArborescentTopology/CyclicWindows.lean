import ArborescentTopology.CircleMesh

/-!
# Contiguous runs at every scale with exactly one entry and exit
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

variable {N : ℕ} [NeZero N] {z : Source} {s r b a : ℝ} {i j : Index N}

def radius (N : ℕ) (s : ℝ) : ℤ := ⌊s / width N⌋

def window (i : Index N) (s : ℝ) : Set (Index N) := loc ⁻¹' arc (loc i) s

theorem mem_radius {k : ℤ} :
    (k : ℝ)*width N ∈ Icc (-s) s ↔ k ∈ Icc (-(radius N s)) (radius N s) := by
  rw [mem_Icc,mem_Icc,radius,neg_le,neg_le (a := ⌊s / width N⌋),Int.le_floor,Int.le_floor,
    le_div_iff₀ (width_pos N),le_div_iff₀ (width_pos N),Int.cast_neg,neg_mul]

theorem radius_nn (N) [NeZero N] (h : 0 ≤ s) : 0 ≤ radius N s :=
  Int.floor_nonneg.mpr (div_nonneg h (width_pos N).le)

theorem mem_window :
    j ∈ window i s ↔ ∃ k ∈ Icc (-(radius N s)) (radius N s), add i k = j := by
  constructor
  · intro p
    obtain ⟨k,t,w⟩ := loc_arc p
    exact ⟨k,mem_radius.mp t,w⟩
  rintro ⟨k,t,rfl⟩
  exact ⟨_,mem_radius.mpr t,(loc_add _ _).symm⟩

theorem index_equal (p : s < 1) {k l : ℤ} (u : k ∈ Icc (-(radius N s)) (radius N s))
    (v : l ∈ Icc (-(radius N s)) (radius N s)) (e : add i k = add i l) : k = l := by
  have t := congrArg loc e
  rw [loc_add,loc_add] at t
  have w := arc_injective (loc i) p (mem_radius.mpr u) (mem_radius.mpr v) t
  exact_mod_cast mul_right_cancel₀ (width_pos N).ne' w

theorem ends_out (i : Index N) (p : 0 ≤ s) (u : s + width N < 1) {k : ℤ}
    (j : k = radius N s + 1 ∨ k = -(radius N s) - 1) : add i k ∉ window i s := by
  have w := radius_nn N p
  have m : (radius N s : ℝ)*width N ≤ s :=
    (mem_radius.mpr (show radius N s ∈ Icc _ _ from ⟨by omega,le_rfl⟩)).2
  have a : (k:ℝ)*width N ∈ Icc (-(s+width N)) (s+width N) := by
    have t : 0 ≤ (radius N s : ℝ)*width N :=
      mul_nonneg (by exact_mod_cast w) (width_pos _).le
    rcases j with rfl|rfl <;> rw [mem_Icc] <;> push_cast <;>
      constructor <;> linarith [width_pos N]
  intro y
  obtain ⟨l,q,t⟩ := mem_window.mp y
  have b : (l:ℝ)*width N ∈ Icc (-(s+width N)) (s+width N) :=
    Icc_subset_Icc (neg_le_neg (le_add_of_nonneg_right (width_pos _).le))
      (le_add_of_nonneg_right (width_pos _).le) (mem_radius.mpr q)
  have := index_equal u (mem_radius.mp b) (mem_radius.mp a) t
  rw [mem_Icc] at q
  omega

theorem exit_iff (p : 0 ≤ s) (u : s + width N < 1) (t : j ∈ window i s) :
    add j 1 ∉ window i s ↔ j = add i (radius N s) := by
  constructor
  · obtain ⟨k,q,rfl⟩ := mem_window.mp t
    rw [index_add,mem_window]
    intro a
    by_cases v : k = radius N s
    · rw [v]
    rw [mem_Icc] at q
    exact False.elim (a ⟨k+1,by rw [mem_Icc];omega,rfl⟩)
  intro w
  rw [w,index_add]
  exact ends_out _ p u (.inl rfl)

theorem enter_iff (p : 0 ≤ s) (u : s + width N < 1) (t : j ∈ window i s) :
    add j (-1) ∉ window i s ↔ j = add i (-(radius N s)) := by
  constructor
  · obtain ⟨k,q,rfl⟩ := mem_window.mp t
    rw [index_add,mem_window]
    intro a
    by_cases v : k = -(radius N s)
    · rw [v]
    rw [mem_Icc] at q
    exact False.elim (a ⟨k-1,by rw [mem_Icc];omega,rfl⟩)
  intro w
  rw [w,index_add]
  exact ends_out _ p u (.inr rfl)

omit [NeZero N] in
theorem window_component (t : j ∈ window i s) : j.1 = i.1 := arc_component t

omit [NeZero N] in
theorem window_step {G : Source → X} (h : Step G r s b) (i : Index N) :
    ((G ∘ loc (N:=N)) ⁻¹' Metric.closedBall (G (loc i)) b ⊆ window i s) ∧
    ((G ∘ loc) '' window i s ⊆ Metric.ball (G (loc i)) r) :=
  ⟨fun _ t => inside_arc _ _ ((h _).1 t),by
    rintro _ ⟨j,t,rfl⟩
    exact (h (loc i)).2 ⟨loc j,t,rfl⟩⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
