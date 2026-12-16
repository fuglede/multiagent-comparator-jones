import ArborescentTopology.EndShear
import ArborescentTopology.Adjust
import ArborescentTopology.SumGlue

/-!
# Moving any integral shear across a horizontal sum

The maps on the two subballs agree at their common disk. The resulting
map fixes the whole outside sphere, so the Alexander isotopy applies.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

def left (n : ℤ) := (Isotopy.constant reflect).compose
  ((right (-n)).compose (Isotopy.constant reflect))

theorem left_apply (n : ℤ) (t : I) (p : Boundary) :
    (left n).atTime t p = reflect ((right (-n)).atTime t (reflect p)) := rfl

theorem left_start (n : ℤ) :
    ⇑((left n).atTime 0) = onSphere ⟨M.twist n, ⟨0, -n⟩⟩ := by
  funext p
  rw [left_apply, right_start]
  obtain ⟨z, rfl⟩ := projection.surjective p
  change proj (affine reflection (affine ⟨M.twist (-n), ⟨0,0⟩⟩ (affine reflection z))) =
    proj (affine ⟨M.twist n, ⟨0,-n⟩⟩ z)
  apply congrArg proj
  simp [reflection, affine, linear, M.twist, shift]
  ring

theorem left_marks (n : ℤ) (p : Boundary) (h : Path.Corner p) (t : I) :
    (left n).atTime t p = (left n).atTime 0 p := by
  have k : Path.Corner (reflect p) := by
    obtain ⟨⟨i, b⟩, rfl⟩ := (marked_iff _).mp h
    rw [← disk_mark, reflect_disk, disk_mark]
    exact (marked_iff _).mpr ⟨_, rfl⟩
  rw [left_apply, left_apply, right_marks (-n) _ k t]

theorem left_fixed (n : ℤ) (d : Diamond) :
    (left n).atTime 1 (disk true d) = disk true d := by
  rw [left_apply, reflect_disk, Bool.not_true, right_fixed, reflect_disk]
  rfl

attribute [local irreducible] Ball.pt

theorem slide (n : ℤ) {A B : Set Ball} (a : Collared A) (b : Collared B) :
    Relative (join (action (M.twist n) ⟨0, 0⟩ A) B)
      (join A (action (M.twist n) ⟨0, -n⟩ B)) := by
  obtain ⟨f, u, v⟩ := a.extend (right n) (right_marks n)
  obtain ⟨g, w, z⟩ := b.extend (left n) (left_marks n)
  rw [right_start] at u
  rw [left_start] at w
  have e (d : Diamond) : f.symm (pt 1 (disk false d)) = pt 1 (disk false d) := by
    apply f.symm_apply_eq.mpr
    rw [v, right_fixed]
  have k (d : Diamond) : g (pt 1 (disk true d)) = pt 1 (disk true d) := by
    rw [z, left_fixed]
  have l : Fits f.symm g := by
    intro d
    obtain ⟨y, h⟩ := keeps_right _ (right_fixed (-n)) d
    refine ⟨y, f.symm_apply_eq.mpr ?_, ?_⟩
    · rw [v, ← h]
      have m (p : Boundary) : (right n).atTime 1 ((right (-n)).atTime 1 p) = p :=
        ((right n).atTime 1).apply_symm_apply _
      rw [m]
    rw [z, left_apply, reflect_disk, Bool.not_false, h, reflect_disk]
    rfl
  have r : Fits f g.symm := by
    intro d
    obtain ⟨y, h⟩ := keeps_right _ (right_fixed n) d
    refine ⟨y, by rw [v, h], g.symm_apply_eq.mpr ?_⟩
    rw [z, left_apply, reflect_disk, Bool.not_false, ← h]
    have m (p : Boundary) : (right (-n)).atTime 1 ((right n).atTime 1 p) = p :=
      ((right n).atTime 1).symm_apply_apply _
    rw [m, reflect_disk]
    rfl
  rw [action, action, ← u, ← w]
  have j := relative_paste f.symm g l r e k (f '' A) B
  simpa only [Set.image_image, Homeomorph.symm_apply_apply, Set.image_id'] using j

end Jones.Arborescent.Pillow.Geometry.SumBall
