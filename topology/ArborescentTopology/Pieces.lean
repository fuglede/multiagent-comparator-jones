import ArborescentTopology.Diagram
import ArborescentTopology.Components

/-!
# The compact connected pieces of the two matchings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Resolution

open Topology unitInterval Ball SumBall

open Patch

attribute [local irreducible] Ball.pt slice SumBall.embed

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem Piece.path {f : I → X} (c : Continuous f) : Piece (Set.range f) :=
  ⟨isCompact_range c, isConnected_range c⟩

theorem Partition.motion {A B : Set X} {n} (h : Partition A n) (r : Ambient A B) :
    Partition B n := by
  obtain ⟨H, _, rfl⟩ := r
  exact h.image (H.atTime 1).continuous (H.atTime 1).injective

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem mapped_disjoint {f : X → Y} {A B : Set X} (i : Function.Injective f)
    (d : Disjoint A B) : Disjoint (f '' A) (f '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, a, rfl⟩ ⟨y, b, e⟩
  exact Set.disjoint_left.mp d a (i e ▸ b)

theorem physical_piece (i : Bool) : Piece (physical i) := by
  suffices h : Piece (physical false) by
    cases i
    · exact h
    · exact (physical_mirror false) ▸ h.image mirror.continuous
  let f (b : Bool) := fun r => pt r (mark (false, b))
  have p (b) : Piece (Set.range (f b)) :=
    .path (pt_continuous.comp (continuous_id.prodMk continuous_const))
  have e : rays = Set.range (f false) ∪ Set.range (f true) := by
    ext x
    simp [rays, f, Bool.exists_bool]
  have z : Piece rays := by
    rw [e]
    exact (p false).union (p true) ⟨f false 0, ⟨0, rfl⟩, ⟨0, pt_eq.mpr ⟨rfl, Or.inl rfl⟩⟩⟩
  have a := z.image bendMap.symm.continuous
  rw [← physical_rays, Set.image_image] at a
  simpa using a

theorem physical_end (i b : Bool) : pt 1 (mark (i, b)) ∈ physical i :=
  Or.inr ⟨1, unitInterval.le_one _, b, rfl⟩

theorem cap_position {x : Ball} (h : x ∈ physical false) :
    ∃ (s : I) (d : Diamond), s ≤ SumBall.quarter ∧ norm d.val ≤ 1 / 2 ∧ slice s d = x := by
  rw [physical_cap] at h
  rcases h with ⟨t, rfl⟩ | ⟨s, c, b, rfl⟩
  · exact ⟨_, _, le_rfl, bar_norm t, rfl⟩
  · exact ⟨_, _, c, (norm_endpoint b).le, rfl⟩

theorem caps_apart : Disjoint (physical false) (physical true) := by
  rw [Set.disjoint_left, ← show mirror '' physical false = physical true from physical_mirror false]
  rintro _ a ⟨y, b, rfl⟩
  obtain ⟨s, d, hs, hd, e⟩ := cap_position a
  obtain ⟨t, u, ht, _, rfl⟩ := cap_position b
  rw [reflect_slice, slice_eq] at e
  change (s : ℝ) ≤ 1 / 4 at hs
  change (t : ℝ) ≤ 1 / 4 at ht
  rcases e.2 with m | m
  · rw [m, coe_symm_eq] at hs
    linarith
  · linarith

def strand (b : Bool) := Set.range (fun s => slice s (endpoint b))

theorem strand_piece (b) : Piece (strand b) :=
  .path (slice_continuous.comp (continuous_id.prodMk continuous_const))

theorem strand_end (i b : Bool) : pt 1 (mark (i, b)) ∈ strand b := by
  exact ⟨bit i, by dsimp only; rw [slice_end, disk_mark]⟩

theorem horizontal_strands : flat = strand false ∪ strand true := by
  rw [flat_eq]
  ext x
  simp [strand, Bool.exists_bool]

end Jones.Arborescent.Pillow.Geometry.Resolution
