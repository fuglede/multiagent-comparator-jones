import ArborescentTopology.SeriesSide

/-!
# Embedding a closed side by changing the gluing away from it
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    {f : X → Y} {V : Set Y} {y : Y}

theorem covered_near (c : IsClosedMap f) (r : Set.range f ∈ 𝓝 y)
    (u : ∀ x, f x = y → f ⁻¹' V ∈ 𝓝 x) : V ∈ 𝓝 y := by
  have n : y ∉ f '' (interior (f ⁻¹' V))ᶜ := by
    rintro ⟨x,g,e⟩
    exact g (mem_interior_iff_mem_nhds.mpr (u x e))
  filter_upwards [r,(c _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds n] with w t a
  obtain ⟨x,rfl⟩ := t
  exact show x ∈ f ⁻¹' V from interior_subset (show x ∈ interior (f ⁻¹' V) by
    by_contra v
    exact a ⟨x,v,rfl⟩)

variable [CompactSpace X] [T2Space Y] [CompactSpace W] [T2Space W] {L : Set W}
    {b : Boundary → W} {p : X → W}

/-- The two gluing maps agree on all identifications above the chosen
closed side. The second image must contain a neighborhood there. -/
theorem Side.reglue (s : Side b L) (c : Continuous p) (a : Function.Surjective p)
    (d : Continuous f) (k : ∀ x, p x ∈ L → ∀ y, p x = p y ↔ f x = f y)
    (u : ∀ x, p x ∈ L → Set.range f ∈ 𝓝 (f x)) :
    ∃ i : L → Y, IsEmbedding i ∧ IsOpen (i '' (Set.range (rimOf s.inside))ᶜ) := by
  let i (x : L) := f (Function.surjInv a x.val)
  have e (x : L) : p (Function.surjInv a x.val) = x.val :=
    Function.rightInverse_surjInv a x.val
  have h (x : L) (y : X) : x.val = p y ↔ i x = f y := by
    rw [← e x]
    exact k _ (by rw [e];exact x.prop) y
  have z : Function.Injective i := fun x y g =>
    Subtype.ext (((h x _).mpr g).trans (e y))
  have g : Continuous i := by
    let j (x : p ⁻¹' L) : L := ⟨p x.val,x.prop⟩
    have t : Function.Surjective j := fun y =>
      ⟨⟨_,show p (Function.surjInv a y.val) ∈ L by rw [e];exact y.prop⟩,Subtype.ext (e y)⟩
    have := isCompact_iff_compactSpace.mp (s.closed.preimage c).isCompact
    have v : IsQuotientMap j := .of_surjective_continuous t
      ((c.comp continuous_subtype_val).subtype_mk _)
    apply v.continuous_iff.mpr
    rw [show i ∘ j = f ∘ Subtype.val from funext (fun x => (h (j x) x.val).mp rfl)]
    exact d.comp continuous_subtype_val
  have := isCompact_iff_compactSpace.mp s.closed.isCompact
  refine ⟨i,(g.isClosedEmbedding z).isEmbedding,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨x,t,rfl⟩
  apply covered_near d.isClosedMap (u _ (by rw [e];exact x.prop))
  intro y m
  have n := (h x y).mpr m.symm
  have j : p y ∈ (Subtype.val '' (Set.range (rimOf s.inside))ᶜ : Set W) := ⟨x,t,n⟩
  filter_upwards [(s.open_inside.preimage c).mem_nhds j] with w r
  obtain ⟨l,g,q⟩ := r
  exact ⟨l,g,(h l w).mp q⟩

theorem Side.reglue_ball (s : Side b L) (c : Continuous p) (a : Function.Surjective p)
    {q : X → Model} (d : Continuous q) (k : ∀ x, p x ∈ L → ∀ y, p x = p y ↔ q x = q y)
    (u : ∀ x, p x ∈ L → Set.range q ∈ 𝓝 (q x)) : BoundsBall b := by
  obtain ⟨i,j,o⟩ := s.reglue c a d k u
  obtain ⟨f,t,_⟩ := s.in_sphere (round.isEmbedding.comp j)
    (by rw [Set.image_comp];exact round.isOpenMap _ o)
  exact ⟨f,t⟩

end Jones.Arborescent.Pillow.Geometry.Brown
