import ArborescentTopology.NarrowBand

/-!
# Boundary collars and interior charts survive the annular gluing, including its rim
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

def annular : Interface Tube := ⟨belt true,belt false,belt_embedding _,belt_embedding _⟩

abbrev AnnulusBand := annular.bands.Space

def pattern : AnnulusBand → Solid :=
  combineSolid ∘ annular.put (C := standard) (D := standard) modelCollar modelCollar

theorem pattern_embedding : IsEmbedding pattern :=
  combine_embedding.comp (annular.embedding (C := standard) (D := standard) _ _)

def OnFaces (u : AnnulusBand) :=
  (∃ t, annular.bands.left (atWall t) = u) ∨ ∃ t, annular.bands.right (atWall t) = u

theorem pattern_near {u : AnnulusBand} (e : OnFaces u) : Set.range pattern ∈ 𝓝 (pattern u) := by
  let f := annular.put (C := standard) (D := standard) modelCollar modelCollar
  have t : annular.Surface standard standard (f u) := by
    rcases e with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact .inl ⟨v,congrArg joinedSolid.left (band_wall v).symm⟩
    exact .inr ⟨v,congrArg joinedSolid.right (band_wall v).symm⟩
  exact near_comp combine_embedding (by rw [Set.range_eq_univ.mpr combine_onto];exact univ_mem)
    (annular.near (C := standard) (D := standard) modelCollar modelCollar t)

theorem exposed (v : Torus) : ∃ u, OnFaces u ∧ pattern u = wall v := by
  obtain ⟨i,z,rfl⟩ := belt_onto v
  cases i
  · exact ⟨_,.inl ⟨belt false z,rfl⟩,
      (congrArg (part false) (band_wall _)).trans (part_end _ _)⟩
  exact ⟨_,.inr ⟨belt true z,rfl⟩,
    (congrArg (part true) (band_wall _)).trans (part_end _ _)⟩

def outside (v : Torus) := (exposed v).choose

theorem outside_eq (v) : pattern (outside v) = wall v := (exposed v).choose_spec.2

theorem outside_collar : Nonempty (Collar outside) := by
  apply modelCollar.pull pattern_embedding outside_eq
  intro t
  rw [← outside_eq t]
  exact pattern_near (exposed t).choose_spec.1

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}
variable (F : Collar C.port) (G : Collar D.port)

theorem put_outside (v : Torus) : annular.put F G (outside v) = outer C D v := by
  obtain ⟨i,z,rfl⟩ := belt_onto v
  cases i
  · have e : outside (belt false z) = annular.bands.left (atWall (belt false z)) := by
      apply pattern_embedding.injective
      rw [outside_eq]
      exact ((congrArg (part false) (band_wall _)).trans (part_end _ _)).symm
    rw [e,outer_left]
    exact congrArg (attachments C D).left (F.wall _)
  have e : outside (belt true z) = annular.bands.right (atWall (belt true z)) := by
    apply pattern_embedding.injective
    rw [outside_eq]
    exact ((congrArg (part true) (band_wall _)).trans (part_end _ _)).symm
  rw [e,outer_right]
  exact congrArg (attachments C D).right (G.wall _)

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

include F G in
theorem joined_collar : Nonempty (Collar (outer C D)) := by
  obtain ⟨p⟩ := outside_collar
  apply p.push (annular.embedding F G) (put_outside F G)
  intro v
  apply annular.near
  obtain ⟨i,z,rfl⟩ := belt_onto v
  cases i
  · exact .inl ⟨_,(outer_left C D z).symm⟩
  exact .inr ⟨_,(outer_right C D z).symm⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
theorem face_onto {x} (e : annular.Surface C D x) :
    ∃ u, OnFaces u ∧ annular.put F G u = x := by
  rcases e with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨_,.inl ⟨t,rfl⟩,congrArg (attachments C D).left (F.wall t)⟩
  exact ⟨_,.inr ⟨t,rfl⟩,congrArg (attachments C D).right (G.wall t)⟩

theorem Bordered.sum (p : Bordered C.port) (q : Bordered D.port) :
    Bordered (horizontal_sum C D).port := by
  obtain ⟨F⟩ := p.collar
  obtain ⟨G⟩ := q.collar
  refine ⟨joined_collar F G,?_⟩
  intro x h
  by_cases e : annular.Surface C D x
  · obtain ⟨u,b,rfl⟩ := face_onto F G e
    apply Around.push (annular.embedding F G) (annular.near F G e)
    apply Around.pull pattern_embedding (pattern_near b)
    apply inside_solid
    rintro ⟨v,k⟩
    have d := pattern_embedding.injective ((outside_eq v).trans k)
    exact h ⟨v,(put_outside F G v).symm.trans (congrArg _ d)⟩
  exact annular.away p q e

end Jones.Arborescent.Pillow.Geometry.Charts
