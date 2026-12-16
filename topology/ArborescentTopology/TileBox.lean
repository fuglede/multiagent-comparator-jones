import ArborescentTopology.Tile
import ArborescentTopology.Slide

/-!
# An affine twist on any collared tangle is one crossing on its right
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

def exponent (b : Bool) : ℤ := if b then -1 else 1

def crossing (inv : Bool) : Set Ball :=
  {x | ∃ b s, slice s (track inv b s) = x}

def delay (inv : Bool) (s : I) := Disk.side inv (max 0 (2 * (s : ℝ) - 1))

theorem delay_continuous (b : Bool) : Continuous (delay b) := by
  unfold delay
  cases b <;> simp only [Disk.side, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem delay_first (b : Bool) (s : I) : delay b (scale false s) = 0 := by
  have e : 2 * (scale false s : ℝ) - 1 ≤ 0 := by
    change 2 * ((0 + (s : ℝ)) / 2) - 1 ≤ 0
    linarith [s.prop.2]
  cases b <;> simp [delay, max_eq_left e, Disk.side]

theorem delay_last (b : Bool) (s : I) : delay b (scale true s) = Disk.side b (s : ℝ) := by
  have e : 2 * (scale true s : ℝ) - 1 = (s : ℝ) := by
    change 2 * ((1 + (s : ℝ)) / 2) - 1 = _
    ring
  rw [delay, e, max_eq_right s.prop.1]

theorem delay_end (b : Bool) (i : Bool) (d : Diamond) :
    disk i (rotate (delay b (bit i)) d) = (right (exponent b)).atTime 1 (disk i d) := by
  cases i
  · have e : delay b (bit false) = 0 := by cases b <;> norm_num [delay, bit, Disk.side]
    rw [e, rotate_zero, right_fixed]
  cases b
  · have e : delay false (bit true) = 1 := by norm_num [delay, bit, Disk.side]
    rw [e]
    exact disk_rotate d
  have e : delay true (bit true) = -1 := by norm_num [delay, bit, Disk.side]
  rw [e]
  change disk true _ = ((right 1).atTime 1).symm (disk true d)
  apply ((right 1).atTime 1).eq_symm_apply.mpr
  rw [← disk_rotate, rotate_add, add_neg_cancel, rotate_zero]

attribute [local irreducible] Ball.pt slice embed rotate

theorem insert (A : Set Ball) (b : Bool) :
    ∃ H : Ball ≃ₜ Ball, H '' join A flat = join A (crossing b) ∧
      ∀ p, H (pt 1 p) = pt 1 ((right (exponent b)).atTime 1 p) := by
  obtain ⟨H, e⟩ := twist_slices (delay b) (delay_continuous b)
  have f (x : Ball) : H (embed false x) = embed false x := by
    obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
    rw [embed_slice, e, delay_first, rotate_zero]
  have g (s i) : H (embed true (slice s (endpoint i))) =
      embed true (slice s (track b i s)) := by
    rw [embed_slice, e, delay_last, track, embed_slice]
  refine ⟨H, ?_, ?_⟩
  · simp only [join, Set.image_union, Set.image_image, f]
    congr 1
    ext x
    rw [flat_eq]
    constructor
    · rintro ⟨_, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, s, rfl⟩, (g s i).symm⟩
    · rintro ⟨_, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, s, rfl⟩, g s i⟩
  intro p
  obtain ⟨i, d, rfl⟩ := disk_onto p
  rw [← slice_end, e, slice_end, delay_end]

theorem twist_crossing {A : Set Ball} (a : Collared A) (b : Bool) :
    Relative (action (M.twist (exponent b)) ⟨0, 0⟩ A) (join A (crossing b)) := by
  obtain ⟨K, k, v⟩ := a.extend (right (exponent b)) (right_marks _)
  rw [right_start] at k
  obtain ⟨J, _, j, m⟩ := neutral a
  obtain ⟨H, u, e⟩ := insert A b
  apply Relative.of_fixed ((K.symm.trans (J.atTime 1)).trans H)
  · intro p
    obtain ⟨q, rfl⟩ := ((right (exponent b)).atTime 1).surjective p
    change H (J.atTime 1 (K.symm _)) = _
    rw [← v q, Homeomorph.symm_apply_apply, j, e, v]
  · rw [action, ← k]
    change (fun x => H (J.atTime 1 (K.symm x))) '' _ = _
    rw [Set.image_image]
    simp only [Homeomorph.symm_apply_apply]
    rw [← Set.image_image, m, u]

end Jones.Arborescent.Pillow.Geometry.SumBall
