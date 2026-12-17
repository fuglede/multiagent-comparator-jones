import ArborescentTopology.LocalRegluing

/-!
# Two embedded pieces meeting along a marked disk in the equator
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph Branched Ball

def unit : Set Plane := {p | p.1^2+p.2^2 < 1}

def foot (p : Plane) : Space := (p,-Real.sqrt (1-p.1^2-p.2^2))

/-- The part meeting the boundary has prescribed coordinates on the lower
hemisphere. At each interior point of the disk the piece fills a neighborhood. -/
structure Contact {X : Type} [TopologicalSpace X] (j : Plane → Torus)
    (i : Torus → X) (f : X → Ball) : Prop where
  embedding : IsEmbedding f
  meet : ∀ x, f x ∈ Ball.edge → ∃ p, x = i (j p) ∧ (f x).val = foot p
  face : ∀ p ∈ unit, (f (i (j p))).val = foot p ∧ f (i (j p)) ∈ Ball.edge
  fills : ∀ x, (x ∉ Set.range i ∨ x ∈ i '' (j '' unit)) → Set.range f ∈ 𝓝 (f x)

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    {j : Plane → Torus} {i : Torus → X} {k : Torus → Y}
    {f : X → Ball} {g : Y → Ball} {l : X → W} {r : Y → W} {L : Set W}

theorem Contact.across (d : Contact j i f) (e : Contact j k g)
    (s : Joint i k l r) (u : (l ∘ i) ⁻¹' L ⊆ j '' unit)
    {x : X} (a : l x ∈ L) (y : Y) {b c : Bool} (v : b ≠ c) :
    l x = r y ↔ hem b (f x) = hem c (g y) := by
  constructor
  · intro h
    obtain ⟨z,rfl,rfl⟩ := (s.meet _ _).mp h
    obtain ⟨p,m,rfl⟩ := u a
    exact hem_eq.mpr ⟨Subtype.ext ((d.face p m).1.trans (e.face p m).1.symm),
      .inr ((mem_edge _).mp (d.face _ m).2)⟩
  intro h
  obtain ⟨t,n⟩ := hem_eq.mp h
  have b := (mem_edge _).mpr (n.resolve_left v)
  obtain ⟨p,m,w⟩ := d.meet _ b
  obtain ⟨q,z,h⟩ := e.meet _ (t ▸ b)
  have w' : p = q := congrArg Prod.fst (w.symm.trans ((congrArg Subtype.val t).trans h))
  exact (s.meet _ _).mpr ⟨j p,m,by rwa [w']⟩

theorem flip_subset (s : Joint i k l r) (u : (l ∘ i) ⁻¹' L ⊆ j '' unit) :
    (r ∘ k) ⁻¹' L ⊆ j '' unit := by
  intro z a
  exact u (show l (i z) ∈ L by rw [s.touch];exact a)

theorem Contact.eq_on (d : Contact j i f) (e : Contact j k g)
    (s : Joint i k l r) (u : (l ∘ i) ⁻¹' L ⊆ j '' unit) :
    ∀ x : X ⊕ Y, Sum.elim l r x ∈ L → ∀ y, Sum.elim l r x = Sum.elim l r y ↔
      Sum.elim (hem false ∘ f) (hem true ∘ g) x = Sum.elim (hem false ∘ f) (hem true ∘ g) y := by
  rintro (x|x) a (y|y)
  · simp only [Sum.elim_inl,Function.comp_apply,s.left.injective.eq_iff,
      (hem_embedding _).injective.eq_iff,d.embedding.injective.eq_iff]
  · exact d.across e s u a y (by decide)
  · exact e.across d s.exchange (flip_subset s u) a y (by decide)
  simp only [Sum.elim_inr,Function.comp_apply,s.right.injective.eq_iff,
    (hem_embedding _).injective.eq_iff,e.embedding.injective.eq_iff]

end Jones.Arborescent.Pillow.Geometry.Brown
