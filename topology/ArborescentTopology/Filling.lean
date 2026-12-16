import ArborescentTopology.MatchCovers

/-!
# The double cover of a numerator closure as a gluing along the reflected torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open Ball Three
attribute [local instance] two_pos
attribute [local irreducible] pt act hem

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set Ball}
variable (C : TangleCover X A) (D : TangleCover Y B)

def filling : Ports Torus X Y :=
  ⟨C.port,D.port ∘ seam,C.embedding,D.embedding.comp seam.isEmbedding⟩

theorem filling_seam (t : Torus) :
    (filling C D).left (C.port t) = (filling C D).right (D.port (seam t)) :=
  (filling C D).seam t

theorem filling_match :
    Match (filling C D) C D (hem false) (hem true ∘ coneMap reflect) := by
  refine ⟨hem_embedding false,(hem_embedding true).comp (coneMap reflect).isEmbedding,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨⟨i,x⟩,rfl⟩ := stitch_onto w
    cases i
    · exact .inl ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (coneMap reflect).surjective x
    exact .inr ⟨y,rfl⟩
  · intro z
    change hem false (C.map (C.port z)) = hem true (coneMap reflect (D.map (D.port (seam z))))
    have e : reflect (forget (seam z)) = forget z := by
      change onSphere reflection (forget (lift reflection z)) = _
      rw [lift_forget,reflection_twice]
    rw [C.over,D.over,coneMap_pt,e]
    exact hem_eq.mpr ⟨rfl,.inr ⟨_,rfl⟩⟩
  · intro z
    change (filling C D).left (C.deck (C.port z)) =
      (filling C D).right (D.deck (D.port (seam z)))
    rw [C.equivariant,D.equivariant,← show seam (-z) = -seam z from lift_neg _ _]
    exact filling_seam C D _
  intro x y e
  have t := (hem_eq.mp e).2.resolve_left (by decide)
  exact (C.boundary x).mp t

/-- Attaching a rational tangle identifies the complete meridian circle
of the filling solid torus with the reflected slope in the exterior chart. -/
theorem meridian_seam (d k t) :
    (filling C D).right (D.port (line d k t)) =
      (filling C D).left (C.port (line (d.dual.sign (-1)) (reflection.move k) t)) := by
  rw [← seam_line, filling_seam]
  exact congrArg ((filling C D).right ∘ D.port) (seam.symm_apply_apply _).symm

theorem meets_left (y : Y) :
    (filling C D).right y ∈ Set.range (filling C D).left ↔ y ∈ Set.range D.port := by
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨z,_,rfl⟩ := (filling C D).meet.mp e
    exact ⟨seam z,rfl⟩
  rintro ⟨z,rfl⟩
  obtain ⟨t,rfl⟩ := seam.surjective z
  exact ⟨_,filling_seam C D t⟩

variable [CompactSpace X] [CompactSpace Y]

theorem closed_cover :
    BranchMap (filling_match C D).map (filling_match C D).deck (numerator A B) := by
  rw [numerator,link,Set.image_image]
  exact (filling_match C D).branched

theorem round_cover :
    BranchMap (Three.round ∘ (filling_match C D).map) (filling_match C D).deck
      (Three.round '' numerator A B) := (closed_cover C D).transport Three.round

variable [T2Space X] [T2Space Y]

theorem presented_cover {K : Set RoundThree} (h : Ambient K (Three.round '' numerator A B)) :
    ∃ p : (filling C D).Space → RoundThree, BranchMap p (filling_match C D).deck K ∧
      IsCoveringMapOn p Kᶜ := by
  obtain ⟨H,_,t⟩ := h.symm
  have e := (round_cover C D).transport (H.atTime 1)
  rw [t] at e
  exact ⟨_,e,e.covering⟩

theorem filling_disk {d : V} (u : Meridian D.port d) (k : V) :
    ∃ (E : Diamond → (filling C D).Space) (w : ℤ), IsEmbedding E ∧
      (∀ x, E x ∈ Set.range (filling C D).left ↔ SumBall.norm x.val = 1) ∧
      ∀ t : ℝ, E (rim (phase t)) =
        (filling C D).left (C.port (line (d.dual.sign (-1)) (reflection.move k) (t+w))) := by
  obtain ⟨E,w,a,b,f,_⟩ := u k
  refine ⟨_,w,(filling C D).right_embedding.comp a,?_,?_⟩
  · intro x
    rw [Function.comp_apply,meets_left,b]
  intro t
  rw [Function.comp_apply,f,meridian_seam]

end Jones.Arborescent.Pillow.Geometry.Branched
