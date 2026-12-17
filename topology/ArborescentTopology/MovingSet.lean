import ArborescentTopology.PointBump

/-!
# Simultaneous displacements independent of the labelling
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {N : Type} [Fintype N] {f g : N → Plane} {r : ℝ} {x : Plane}

def slide (r : ℝ) (f g : N → Plane) (x : Plane) :=
  x + ∑ i, tent r (f i) x • (g i - f i)

theorem slide_relabel (r : ℝ) (f g : N → Plane) (e : Equiv.Perm N) (x : Plane) :
    slide r (f ∘ e) (g ∘ e) x = slide r f g x := by
  unfold slide
  exact congrArg (x + ·) (Finset.sum_equiv e (by simp) (fun _ _ => rfl))

theorem slide_refl (r : ℝ) (f : N → Plane) (x : Plane) : slide r f f x = x := by
  simp [slide]

theorem slide_out (u : ∀ i, r ≤ dist x (f i)) : slide r f g x = x := by
  have t (i) := max_eq_right (sub_nonpos.mpr (u i))
  simp [slide,tent,t]

structure Separate (r : ℝ) (f : N → Plane) : Prop where
  pos : 0 < r
  apart : ∀ i j, i ≠ j → 2*r ≤ dist (f i) (f j)

namespace Separate

variable (h : Separate r f) (k : ∀ i, dist (g i) (f i) < r)
include h

omit [Fintype N] in
theorem unique {i j : N} (a : dist x (f i) < r) (b : dist x (f j) < r) : i = j := by
  by_contra v
  linarith [h.apart i j v,dist_triangle_left (f i) (f j) x,
    dist_comm (f i) x,dist_comm (f j) x]

theorem single {i : N} (a : dist x (f i) < r) :
    slide r f g x = bump r (f i) (g i) x := by
  unfold slide bump
  congr 1
  apply Finset.sum_eq_single i
  · intro j _ v
    have d := le_of_not_gt (fun b => v (h.unique b a))
    simp [tent,max_eq_right (sub_nonpos.mpr d)]
  simp

theorem hits (g : N → Plane) (i : N) : slide r f g (f i) = g i := by
  rw [h.single (i := i) (by simpa using h.pos),bump_at h.pos]

include k

theorem inside (x : Plane) (i : N) : dist (slide r f g x) (f i) < r ↔ dist x (f i) < r := by
  by_cases a : ∃ j, dist x (f j) < r
  · obtain ⟨j,a⟩ := a
    rw [h.single a]
    have b := bump_in (k j) a
    exact ⟨fun d => h.unique b d ▸ a,fun d => h.unique a d ▸ b⟩
  rw [slide_out (fun i => le_of_not_gt (not_exists.mp a i))]

theorem bijective : Function.Bijective (slide r f g) := by
  constructor
  · intro x y e
    by_cases a : ∃ i, dist x (f i) < r
    · obtain ⟨i,a⟩ := a
      have b := (h.inside k y i).mp (e ▸ (h.inside k x i).mpr a)
      rw [h.single a,h.single b] at e
      exact (bump_bijective (k i)).1 e
    have u (i) := le_of_not_gt (not_exists.mp a i)
    have v (i) : r ≤ dist y (f i) := by
      rw [← not_lt,← h.inside k,← e,h.inside k]
      exact (u i).not_gt
    rwa [slide_out u,slide_out v] at e
  intro x
  by_cases a : ∃ i, dist x (f i) < r
  · obtain ⟨i,a⟩ := a
    obtain ⟨y,rfl⟩ := (bump_bijective (k i)).2 x
    have v : dist y (f i) < r := by
      by_contra! e
      rw [bump_out e] at a
      exact e.not_gt a
    exact ⟨y,h.single v⟩
  exact ⟨x,slide_out fun i => le_of_not_gt (not_exists.mp a i)⟩

end Separate

end Jones.Arborescent.Pillow.Geometry.Weave
