import ArborescentTopology.TileBox

/-!
# Relative isotopies for the primitive crossing and for diagram composition
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

attribute [local irreducible] Ball.pt slice embed rotate

theorem single_crossing (b : Bool) :
    Relative (action (M.twist (exponent b)) ⟨0, 0⟩ flat) (crossing b) := by
  let f (s : I) := Disk.side b (s : ℝ)
  have c : Continuous f := by
    unfold f
    cases b <;> simp only [Disk.side, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  obtain ⟨H, e⟩ := twist_slices f c
  have h (p : Boundary) : H (pt 1 p) = pt 1 ((right (exponent b)).atTime 1 p) := by
    obtain ⟨i, d, rfl⟩ := disk_onto p
    have m : f (bit i) = delay b (bit i) := by cases i <;> norm_num [delay, f, bit]
    rw [← slice_end, e, m, slice_end, delay_end]
  obtain ⟨K, k, v⟩ := collared_flat.extend (right (exponent b)) (right_marks _)
  rw [right_start] at k
  apply Relative.of_fixed (K.symm.trans H)
  · intro p
    obtain ⟨q, rfl⟩ := ((right (exponent b)).atTime 1).surjective p
    change H (K.symm _) = _
    rw [← v q, Homeomorph.symm_apply_apply, h, v]
  · rw [action, ← k]
    change (fun x => H (K.symm x)) '' _ = _
    rw [Set.image_image]
    simp only [Homeomorph.symm_apply_apply]
    ext x
    rw [flat_eq]
    constructor
    · rintro ⟨_, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨i, s, (e _ _).symm⟩
    · rintro ⟨_, _, rfl⟩
      exact ⟨_, ⟨_, _, rfl⟩, e _ _⟩

theorem join_relative {A B C D : Set Ball} (h : Relative A C) (k : Relative B D) :
    Relative (join A B) (join C D) := by
  obtain ⟨H, _, a, rfl⟩ := h
  obtain ⟨K, _, b, rfl⟩ := k
  have e (i : I) (f : Isotopy Ball) (l : ∀ t, Fixed (f.atTime t)) (p) :
      (f.atTime i).symm (pt 1 p) = pt 1 p :=
    (f.atTime i).symm_apply_eq.mpr (l i p).symm
  exact relative_paste _ _ (fun d => ⟨d, a _ _, b _ _⟩)
    (fun d => ⟨d, e 1 H a _, e 1 K b _⟩) (fun _ => a _ _) (fun _ => b _ _) _ _

theorem action_relative {A B : Set Ball} (h : Relative A B) (g : M) (l : V)
    (k : g.det = 1) : Relative (action g l A) (action g l B) := by
  obtain ⟨H, _, e⟩ := marking_path ⟨g, l⟩ k
  have q : ⇑(H.atTime 1) = onSphere ⟨g, l⟩ := funext e
  rw [action, action, ← q, applyMap_homeo, applyMap_homeo]
  exact h.coneMap_image _

end Jones.Arborescent.Pillow.Geometry.SumBall
