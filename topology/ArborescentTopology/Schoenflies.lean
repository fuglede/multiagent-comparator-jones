import ArborescentTopology.EnclosedSide
import ArborescentTopology.StandardManifold

/-!
# The bicollared Schoenflies theorem in the round three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph Periods Ball

theorem round_vanish : Vanishing RoundThree := by
  obtain ⟨t⟩ := Charts.round_manifold.charts
  have := ChartedSpace.locallyPathConnectedSpace Space RoundThree
  have := Holonomy.round_simply_connected
  intro G _ c k
  apply (exact_iff k north).mpr
  apply MonoidHom.ext
  intro x
  rw [Subsingleton.elim x 1,map_one,map_one]

theorem seam_standard : Joint (pt 1) (pt 1) (hem false) (hem true) ∧ Spans (hem false) (hem true) := by
  constructor
  · refine ⟨hem_embedding _,hem_embedding _,?_⟩
    intro x y
    rw [hem_eq]
    constructor
    · rintro ⟨rfl,e|⟨p,rfl⟩⟩
      · contradiction
      exact ⟨p,rfl,rfl⟩
    rintro ⟨p,rfl,rfl⟩
    exact ⟨rfl,.inr ⟨p,rfl⟩⟩
  intro x
  obtain ⟨⟨i,y⟩,rfl⟩ := stitch_onto x
  cases i
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

theorem pair_glue {W : Type} [TopologicalSpace W] [T2Space W] {b : Boundary → W}
    {f g : Ball → W} (l : Fills b f) (r : Fills b g)
    (u : Set.range f ∪ Set.range g = Set.univ) (m : Set.range f ∩ Set.range g = Set.range b) :
    ∃ e : Model ≃ₜ W, (∀ x, e (hem false x) = f x) ∧ ∀ x, e (hem true x) = g x := by
  have k : Joint (pt 1) (pt 1) f g := by
    refine ⟨l.1,r.1,?_⟩
    intro x y
    constructor
    · intro h
      have a : f x ∈ Set.range f ∩ Set.range g := ⟨⟨_,rfl⟩,_,h.symm⟩
      rw [m] at a
      obtain ⟨p,z⟩ := a
      exact ⟨p,l.1.injective ((l.2.2 p).trans z).symm,r.1.injective ((r.2.2 p).trans (z.trans h)).symm⟩
    rintro ⟨p,rfl,rfl⟩
    exact (l.2.2 p).trans (r.2.2 p).symm
  have s : Spans f g := fun w => show w ∈ Set.range f ∪ Set.range g by rw [u];trivial
  exact seam_standard.1.equivalence k seam_standard.2 s

/-- Both sides of the given sphere are closed balls, with the original marking. -/
theorem schoenflies {b : Boundary → RoundThree} (h : Bicollared b) :
    ∃ e : Model ≃ₜ RoundThree, ∀ p, e (hem false (pt 1 p)) = b p := by
  have : CompactSpace RoundThree := round.surjective.compactSpace round.continuous
  obtain ⟨L,R,l,r,u,m⟩ := h.divide round_vanish
  obtain ⟨f,s,d⟩ := l.in_sphere IsEmbedding.subtypeVal l.open_inside
  obtain ⟨g,t,j⟩ := r.in_sphere IsEmbedding.subtypeVal r.open_inside
  rw [← d,← j] at u m
  obtain ⟨e,a,_⟩ := pair_glue s t u m
  exact ⟨e,fun p => (a _).trans (s.2.2 _)⟩

theorem round_irreducible : Irreducible RoundThree := by
  have : CompactSpace RoundThree := round.surjective.compactSpace round.continuous
  intro b h
  obtain ⟨_,_,l,_⟩ := h.divide round_vanish
  obtain ⟨f,s,_⟩ := l.in_sphere IsEmbedding.subtypeVal l.open_inside
  exact ⟨f,s⟩

end Jones.Arborescent.Pillow.Geometry.Brown
