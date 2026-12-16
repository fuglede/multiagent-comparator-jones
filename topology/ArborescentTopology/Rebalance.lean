import ArborescentTopology.DrawBracket

/-!
# Redistributing the three integral twists at a vertex by a relative isotopy
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Redraw

open Topology unitInterval Ball SumBall

attribute [local irreducible] Ball.pt embed

theorem twist_det (n : ℤ) : (M.twist n).det = 1 := by simp [M.det, M.twist]

theorem twist_mul (n m : ℤ) : (M.twist n).mul (M.twist m) = M.twist (n+m) := by
  simp [M.mul, M.twist]

theorem outer_twist {A B} (a : Collared A) (b : Collared B) (n : ℤ) :
    Relative (action (M.twist n) ⟨0,0⟩ (join A B))
      (join A (action (M.twist n) ⟨0,0⟩ B)) := by
  obtain ⟨g, w, z⟩ := b.extend (right n) (right_marks n)
  obtain ⟨K, k, v⟩ := (a.sum b).extend (right n) (right_marks n)
  rw [right_start] at w k
  have fix (d) : g (pt 1 (disk false d)) = pt 1 (disk false d) := by
    rw [z, right_fixed]
  have f : Fits (.refl _) g := fun d => ⟨d,rfl,fix d⟩
  have r : Fits (.refl _) g.symm :=
    fun d => ⟨d,rfl,g.symm_apply_eq.mpr (fix d).symm⟩
  obtain ⟨H, l, u⟩ := fit_paste (.refl _) g f r
  have e (p) : H (pt 1 p) = K (pt 1 p) := by
    obtain ⟨i,d,rfl⟩ := disk_onto p
    rw [v]
    cases i
    · rw [right_fixed, ← embed_outer false d, l]
      rfl
    · obtain ⟨s,t⟩ := keeps_right _ (right_fixed n) d
      rw [← embed_outer true d, u, z, t, embed_outer]
  rw [action, action, ← k, ← w]
  apply Relative.of_fixed (K.symm.trans H)
  · intro p
    obtain ⟨q,rfl⟩ := ((right n).atTime 1).surjective p
    change H (K.symm _) = _
    rw [← v q, Homeomorph.symm_apply_apply, e]
  · change (fun x => H (K.symm x)) '' _ = _
    rw [Set.image_image]
    simp only [Homeomorph.symm_apply_apply, join, Set.image_union, Set.image_image,
      l, u, Homeomorph.refl_apply, id_eq]

theorem balanced {A B} (a : Collared A) (b : Collared B) (i j k : ℤ) (h : i+j+k = 0) :
    Relative (join A B)
      (action (M.twist i) ⟨0,0⟩
        (join (action (M.twist j) ⟨0,0⟩ A) (action (M.twist k) ⟨0,j⟩ B))) := by
  have m := slide j a (b.marking (M.twist k) ⟨0,j⟩ (twist_det k))
  have p : M.plus ((M.twist j).act ⟨0,j⟩) ⟨0,-j⟩ = ⟨0,0⟩ := by simp [M.plus, M.act, M.twist]
  rw [action_comp, twist_mul, p] at m
  have r := action_relative ((outer_twist a b (j+k)).trans m.symm) (M.twist i) ⟨0,0⟩ (twist_det i)
  rw [action_comp, twist_mul, show i+(j+k)=0 by omega, show M.twist 0 = M.one by rfl,
    show M.plus ((M.twist i).act ⟨0,0⟩) ⟨0,0⟩ = ⟨0,0⟩ by simp [M.plus, M.act, M.twist],
    action_id] at r
  exact r

theorem balanced_closure {A B} (a : Collared A) (b : Collared B) (C : Set Ball)
    (i j k : ℤ) (h : i+j+k = 0) :
    Ambient (Three.numerator (join A B) C)
      (Three.numerator (join (action (M.twist j) ⟨0,0⟩ A) (action (M.twist k) ⟨0,j⟩ B))
        (action (M.twist i) ⟨0,-i⟩ C)) :=
  (Three.numerator_relative (balanced a b i j k h) (.refl C)).trans (Three.transfer_shear ..)

end Jones.Arborescent.Pillow.Geometry.Redraw
