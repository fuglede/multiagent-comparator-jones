import ArborescentTopology.DiskContact

/-!
# Gluing along a disk suffices on the selected side of a sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph Branched Ball

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    {j : Plane → Torus} {i : Torus → X} {k : Torus → Y}
    {f : X → Ball} {g : Y → Ball} {l : X → W} {r : Y → W} {L : Set W}

theorem face_near {V : Set Model} {c : Bool} (x : Ball)
    (a : hem c ⁻¹' V ∈ 𝓝 x) (t : x ∈ Ball.edge → hem (!c) ⁻¹' V ∈ 𝓝 x) :
    V ∈ 𝓝 (hem c x) := by
  apply covered_near stitch_quotient.continuous.isClosedMap
    (by rw [Set.range_eq_univ.mpr stitch_onto];exact univ_mem)
  rintro ⟨d,y⟩ h
  obtain ⟨rfl,v⟩ := hem_eq.mp h
  have b : hem d ⁻¹' V ∈ 𝓝 y := by
    by_cases m : d = c
    · rwa [m]
    rw [show d = !c by cases d <;> cases c <;> simp_all]
    exact t ((mem_edge _).mpr (v.resolve_left m))
  filter_upwards [prod_mem_nhds ((isOpen_discrete {d}).mem_nhds (Set.mem_singleton d)) b] with z u
  change hem z.1 z.2 ∈ V
  rw [show z.1 = d from u.1]
  exact u.2

omit [TopologicalSpace W] in
theorem Contact.near (d : Contact j i f) (e : Contact j k g)
    (u : (l ∘ i) ⁻¹' L ⊆ j '' unit) {x : X} (a : l x ∈ L)
    {V : Set Model} (c : Bool) (v : ∀ x, hem c (f x) ∈ V) (w : ∀ y, hem (!c) (g y) ∈ V) :
    V ∈ 𝓝 (hem c (f x)) := by
  have t (z) (m : i z = x) : z ∈ j '' unit := u (show l (i z) ∈ L by rwa [m])
  apply face_near
  · have b : x ∉ Set.range i ∨ x ∈ i '' (j '' unit) := by
      by_cases h : x ∈ Set.range i
      · obtain ⟨z,m⟩ := h
        exact .inr ⟨_,t z m,m⟩
      exact .inl h
    exact mem_of_superset (d.fills x b) (by rintro _ ⟨z,rfl⟩;exact v z)
  intro h
  obtain ⟨p,y,_⟩ := d.meet _ h
  obtain ⟨z,m,n⟩ := t _ y.symm
  have b : f x = g (k (j z)) := by
    rw [y,← n]
    exact Subtype.ext ((d.face z m).1.trans (e.face z m).1.symm)
  rw [b]
  exact mem_of_superset (e.fills _ (.inr ⟨_,⟨_,m,rfl⟩,rfl⟩))
    (by rintro _ ⟨q,rfl⟩;exact w q)

theorem contact_chart [CompactSpace X] [CompactSpace Y] [CompactSpace W] [T2Space W]
    {b : Boundary → W} (t : Side b L)
    (d : Contact j i f) (e : Contact j k g)
    (s : Joint i k l r) (z : Spans l r) (u : (l ∘ i) ⁻¹' L ⊆ j '' unit) :
    ∃ g : L ≃ₜ Ball, ∀ z, g (rimOf t.inside z) = pt 1 z := by
  have a : Function.Surjective (Sum.elim l r) := by
    intro w
    rcases z w with ⟨x,h⟩|⟨y,h⟩
    · exact ⟨.inl x,h⟩
    exact ⟨.inr y,h⟩
  let V := Set.range (Sum.elim (hem false ∘ f) (hem true ∘ g))
  have p (x) : hem false (f x) ∈ V := ⟨.inl x,rfl⟩
  have q (y) : hem true (g y) ∈ V := ⟨.inr y,rfl⟩
  have h : ∀ x, Sum.elim l r x ∈ L → V ∈ 𝓝 (Sum.elim (hem false ∘ f) (hem true ∘ g) x) := by
    rintro (x|x) m
    · exact d.near e u m false p q
    exact e.near d (flip_subset s u) m true q p
  obtain ⟨i,j,o⟩ := t.reglue (s.left.continuous.sumElim s.right.continuous) a
    (((hem_continuous _).comp d.embedding.continuous).sumElim
      ((hem_continuous _).comp e.embedding.continuous)) (d.eq_on e s u) h
  have := isCompact_iff_compactSpace.mp t.closed.isCompact
  exact t.collar.ball (round.isEmbedding.comp j)
    (by rw [Set.image_comp];exact round.isOpenMap _ o)

theorem contact_ball [CompactSpace X] [CompactSpace Y] [CompactSpace W] [T2Space W]
    {b : Boundary → W} (t : Side b L)
    (d : Contact j i f) (e : Contact j k g)
    (s : Joint i k l r) (z : Spans l r) (u : (l ∘ i) ⁻¹' L ⊆ j '' unit) :
    BoundsBall b := by
  obtain ⟨a,b⟩ := contact_chart t d e s z u
  obtain ⟨f,w,_⟩ := t.fills a b
  exact ⟨f,w⟩

end Jones.Arborescent.Pillow.Geometry.Brown
