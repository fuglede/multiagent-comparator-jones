import ArborescentTopology.Quadrant

/-!
# Concentrating a knotted horizontal strand in the outer quadrant
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Patch (Diamond half)

attribute [local irreducible] Ball.pt wedge slice embed

variable {A B J : Set Ball}

theorem room (a : Collared A) (b : Collared B) (j : Upper J) :
    ∃ H : Ball ≃ₜ Ball, Fixed H ∧
      (∀ x, ¬NE x → (H x ∈ join A J ↔ x ∈ A) ∧ (H x ∈ join B J ↔ x ∈ B)) ∧
      ∀ x, (x ∈ A ↔ x ∈ B) → (H x ∈ join A J ↔ H x ∈ join B J) := by
  obtain ⟨p, h, k⟩ := a.end_strip
  obtain ⟨q, h', k'⟩ := b.end_strip
  let c := max half (max p q)
  have hc : c < 1 := max_lt (show (1:ℝ)/2 < 1 by norm_num) (max_lt h h')
  obtain ⟨H, f, u, v, t, l⟩ := make_room c hc
  suffices g : ∀ x, ((H x ∈ join A J ↔ x ∈ A) ∧ (H x ∈ join B J ↔ x ∈ B)) ∨
      NE x ∧ (H x ∈ join A J ↔ H x ∈ join B J) by
    refine ⟨H, u, fun x r => (g x).resolve_right (fun d => r d.1), ?_⟩
    intro x e
    rcases g x with d | d
    · exact d.1.trans (e.trans d.2.symm)
    · exact d.2
  intro x
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  rw [v]
  rcases le_or_gt s c with m | m
  · rw [t _ m, ← embed_slice]
    exact Or.inl ⟨join_left a j.1 _, join_left b j.1 _⟩
  obtain ⟨g, e, r⟩ := (show half < s ∧ p < s ∧ q < s by
    simpa only [c, max_lt_iff] using m)
  rw [k s e, k' s r, flat_iff]
  obtain ⟨i, y, w⟩ := scale_onto (f s)
  rw [← w, ← embed_slice]
  cases i
  · have z : s ≤ y := by
      have n := l s
      rw [← w] at n
      change ((0 : ℝ) + s) / 2 ≤ (0 + y) / 2 at n
      exact (show (s : ℝ) ≤ y by linarith)
    rw [join_left a j.1, join_left b j.1, k y (e.trans_le z), k' y (r.trans_le z), flat_iff]
    exact Or.inl ⟨Iff.rfl, Iff.rfl⟩
  rw [join_right a j.1, join_right b j.1]
  by_cases n : 0 ≤ d.val.1
  · rw [j.2 _ ((slice_sign y d).2.1.mpr n), flat_iff]
    exact Or.inl ⟨Iff.rfl, Iff.rfl⟩
  by_cases z : norm d.val = 1
  · obtain ⟨p, m⟩ := (slice_boundary (s := y) (d := d)).mpr (Or.inr (Or.inr z))
    have v := j.1.boundary p
    rw [m, flat_iff] at v
    exact Or.inl ⟨v, v⟩
  right
  refine ⟨⟨?_, lt_of_not_ge (fun h => n ((slice_sign s d).2.1.mp h))⟩, Iff.rfl⟩
  rw [(slice_sign s d).1]
  change 1/2 < (s:ℝ) at g
  exact mul_pos (by linarith) (sub_pos.mpr (lt_of_le_of_ne (norm_bounds d).2 z))

theorem commute (a : Collared A) (j : Upper J) (F : Ball ≃ₜ Ball)
    (b : Collared (F '' A)) (edge : ∀ p, ∃ q, pt 1 q = F.symm (pt 1 p)) (fix : ∀ x, NE x → F x = x) :
    Relative (F '' join A J) (join (F '' A) J) := by
  obtain ⟨H, f, w, v⟩ := room a b j
  let K := F.symm.trans (H.symm.trans (F.trans H))
  apply Relative.of_fixed K
  · intro p
    change H (F (H.symm (F.symm _))) = _
    obtain ⟨q, h⟩ := edge p
    rw [← h, H.symm_apply_eq.mpr (f q).symm, h, Homeomorph.apply_symm_apply, f]
  ext x
  obtain ⟨y, rfl⟩ := (F.trans H).surjective x
  rw [in_image, in_image]
  change F.symm (F (H (F.symm (H.symm (H (F y)))))) ∈ _ ↔ H (F y) ∈ _
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  have e : y ∈ A ↔ F y ∈ F '' A := (F.injective.mem_set_image).symm
  by_cases t : NE y
  · rw [fix y t] at e ⊢
    exact v _ e
  have n : ¬NE (F y) := fun h => t ((F.injective (fix _ h)) ▸ h)
  exact (w y t).1.trans (e.trans (w (F y) n).2.symm)

end Jones.Arborescent.Pillow.Geometry.Insertion
