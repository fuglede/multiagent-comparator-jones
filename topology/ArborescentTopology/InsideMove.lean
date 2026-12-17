import ArborescentTopology.InsideCell

/-!
# Compressing a compact subset by a homeomorphism supported in a chart
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem on_range [CompactSpace Y] [T2Space X] {i : Y → X} {g : X → Z}
    (c : Continuous i) (h : Continuous (g ∘ i)) : ContinuousOn g (Set.range i) := by
  have v := IsQuotientMap.of_surjective_continuous Set.rangeFactorization_surjective
    c.rangeFactorization
  exact continuousOn_iff_continuous_domRestrict.mpr (v.continuous_iff.mpr h)

variable [CompactSpace X] [T2Space X]

theorem extend_ball {i : Ball → X} (k : IsEmbedding i) (o : IsOpen (i '' Ball.edgeᶜ))
    (h : Ball ≃ₜ Ball) (s : ∀ x ∈ Ball.edge, h x = x) :
    ∃ f : X ≃ₜ X, (∀ x, f (i x) = i (h x)) ∧ ∀ x ∉ Set.range i, f x = x := by
  let f := Function.extend i (i ∘ h) id
  have a (x) : f (i x) = i (h x) := k.injective.extend_apply _ _ _
  have b (x) (w : x ∉ Set.range i) : f x = x := Function.extend_apply' _ _ _ w
  have v : Set.EqOn f id (i '' Ball.edgeᶜ)ᶜ := by
    intro x u
    by_cases w : x ∈ Set.range i
    · obtain ⟨x,rfl⟩ := w
      exact (a x).trans (congrArg i (s x (by by_contra v;exact u ⟨x,v,rfl⟩)))
    exact b _ w
  have c : ContinuousOn f (Set.range i) :=
    on_range k.continuous (by rw [show f ∘ i = i ∘ h from funext a]
                              exact k.continuous.comp h.continuous)
  have p := c.union_of_isClosed (continuous_id.continuousOn.congr v)
    (isCompact_range k.continuous).isClosed o.isClosed_compl
  rw [show Set.range i ∪ (i '' Ball.edgeᶜ)ᶜ = Set.univ from
    Set.eq_univ_of_forall (fun x => or_iff_not_imp_right.mpr
      (fun u => Set.image_subset_range i _ (not_not.mp u))),continuousOn_univ] at p
  have d : Function.Bijective f := by
    constructor
    · intro x y g
      by_cases m : x ∈ Set.range i
      · obtain ⟨x,rfl⟩ := m
        rw [a] at g
        by_cases n : y ∈ Set.range i
        · obtain ⟨y,rfl⟩ := n
          rw [a] at g
          exact congrArg i (h.injective (k.injective g))
        exact (n ⟨_,g.trans (b y n)⟩).elim
      rw [b x m] at g
      by_cases n : y ∈ Set.range i
      · obtain ⟨y,rfl⟩ := n
        exact (m ⟨_,(a y).symm.trans g.symm⟩).elim
      exact g.trans (b y n)
    intro x
    by_cases m : x ∈ Set.range i
    · obtain ⟨y,rfl⟩ := m
      exact ⟨i (h.symm y),(a _).trans (congrArg i (h.apply_symm_apply _))⟩
    exact ⟨x,b x m⟩
  exact ⟨(Equiv.ofBijective f d).toHomeomorphOfContinuousClosed p p.isClosedMap,a,b⟩

theorem shrink_ball {A : Set Ball} (k : IsCompact A) (m : origin ∈ A)
    (t : A ⊆ Ball.edgeᶜ) {W : Set Ball} (o : IsOpen W) (u : origin ∈ W) :
    ∃ h : Ball ≃ₜ Ball, h origin = origin ∧ (∀ x ∈ Ball.edge, h x = x) ∧ Set.MapsTo h A W := by
  obtain ⟨w,a,b⟩ := k.exists_isMaxOn ⟨_,m⟩ level_continuous.continuousOn
  have d : level w < 1 := lt_of_le_of_ne (level w).prop.2 (t a)
  have q : inner 0 ⊆ W := by
    intro x e
    obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
    change level (pt r p) ≤ 0 at e
    rw [level_pt] at e
    change pt r p ∈ W
    rwa [le_antisymm e (show 0 ≤ r from r.prop.1),origin_pt]
  obtain ⟨v,l,_,y⟩ := enlarge zero_lt_one o q
  obtain ⟨f,_,_,z,_⟩ := Collapse.Change.compress l d
  obtain ⟨h,j⟩ := radial_change f
  refine ⟨h,?_,?_,?_⟩
  · rw [← origin_pt (mark (false,false)),j,f.zero]
  · intro x r
    obtain ⟨p,rfl⟩ := (mem_edge _).mp r
    rw [j,f.one]
  rintro x a
  obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
  apply y
  have g : level (pt r p) ≤ level w := b a
  change level (h (pt r p)) ≤ v
  rw [j,level_pt]
  rw [level_pt] at g
  exact (f.strict.monotone g).trans z

theorem shrink_cell {A W : Set X} (k : IsCompact A) {w : X} (m : w ∈ A)
    {f : Space → X} (v : IsOpenEmbedding f) (s : A ⊆ Set.range f)
    (u : IsOpen W) (p : w ∈ W) :
    ∃ h : X ≃ₜ X, h w = w ∧ (∀ x ∉ Set.range f, h x = x) ∧ Set.MapsTo h A W := by
  obtain ⟨i,b,o,j,d,e⟩ := enclose k m v s
  have t : IsCompact (i ⁻¹' A) := b.isCompact_iff.mpr (by
    rwa [Set.image_preimage_eq_of_subset (d.trans (Set.image_subset_range _ _))])
  have n : i ⁻¹' A ⊆ Ball.edgeᶜ := by
    intro x g
    obtain ⟨y,a,z⟩ := d g
    exact b.injective z ▸ a
  obtain ⟨l,r,g,a⟩ := shrink_ball t (show i origin ∈ A by rwa [j]) n
    (u.preimage b.continuous) (show i origin ∈ W by rwa [j])
  obtain ⟨h,c,q⟩ := extend_ball b o l g
  refine ⟨h,by rw [← j,c,r],fun x z => q x (fun y => z (e y)),?_⟩
  intro x y
  obtain ⟨w,_,rfl⟩ := d y
  rw [c]
  exact a y

end Jones.Arborescent.Pillow.Geometry.Brown
