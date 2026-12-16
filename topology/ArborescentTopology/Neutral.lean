import ArborescentTopology.Reparam

/-!
# The neutral rule by an ambient isotopy fixing the outer sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

variable {A B : Set Ball}

attribute [local irreducible] Ball.pt slice embed

theorem join_left (a : Collared A) (b : Collared B) (x : Ball) :
    embed false x ∈ join A B ↔ x ∈ A := by
  refine ⟨?_, fun h => Or.inl ⟨_, h, rfl⟩⟩
  rintro (⟨y, h, k⟩ | ⟨y, h, k⟩)
  · exact (embed_embedding false).injective k ▸ h
  obtain ⟨d, rfl, rfl⟩ := (embed_meet x y).mp k.symm
  rw [a.boundary, ← embed_flat false, ← k, embed_flat, ← b.boundary]
  exact h

theorem join_right (a : Collared A) (b : Collared B) (y : Ball) :
    embed true y ∈ join A B ↔ y ∈ B := by
  refine ⟨?_, fun h => Or.inr ⟨_, h, rfl⟩⟩
  rintro (⟨x, h, k⟩ | ⟨x, h, k⟩)
  · obtain ⟨d, rfl, rfl⟩ := (embed_meet x y).mp k
    rw [b.boundary, ← embed_flat true, ← k, embed_flat, ← a.boundary]
    exact h
  exact (embed_embedding true).injective k ▸ h

theorem neutral (a : Collared A) : Relative A (join A flat) := by
  obtain ⟨c, h, k⟩ := a.end_strip
  obtain ⟨H, f, u, v, t, l⟩ := make_room c h
  have eq (x : Ball) : H x ∈ join A flat ↔ x ∈ A := by
    obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
    rw [v]
    rcases le_or_gt s c with m | m
    · rw [t _ m, ← embed_slice, join_left a collared_flat]
    rw [k s m, flat_iff]
    obtain ⟨i, r, e⟩ := scale_onto (f s)
    rw [← e, ← embed_slice]
    cases i
    · have p : s ≤ r := by
        have g := l s
        rw [← e] at g
        change ((0 : ℝ) + s) / 2 ≤ (0 + r) / 2 at g
        exact (show (s : ℝ) ≤ r by linarith)
      rw [join_left a collared_flat, k r (m.trans_le p), flat_iff]
    rw [join_right a collared_flat, flat_iff]
  apply Relative.of_fixed H u
  ext x
  obtain ⟨y, rfl⟩ := H.surjective x
  rw [eq]
  constructor
  · rintro ⟨z, m, e⟩
    exact H.injective e ▸ m
  exact fun m => ⟨_, m, rfl⟩

end Jones.Arborescent.Pillow.Geometry.SumBall

namespace Jones.Arborescent.Pillow.Geometry.Three

open Raw Raw.Moves Ball SumBall

theorem AllClosures.neutral {x y : Expr} (h : AllClosures join x y) :
    AllClosures join (.sum x y) O := by
  apply AllClosures.of_sum
  intro A B C a b c
  have e : C = flat := c
  rw [e]
  have k := numerator_relative (Relative.refl A) (SumBall.neutral (placed_collared b)).symm
  exact (((associate A B flat).trans k).transport round).trans (h A B a b)

end Jones.Arborescent.Pillow.Geometry.Three
