import ArborescentTopology.BallCollapse
import ArborescentTopology.Hemispheres

/-!
# A three-ball criterion using a single interior collar
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

local instance : CompactSpace RoundThree := round.surjective.compactSpace round.continuous

variable {X : Type} [MetricSpace X] [CompactSpace X]
    {i : X → RoundThree} {f : X → Ball}

def CoreMap (f : X → Ball) :=
  Continuous f ∧ Function.Surjective f ∧ ∀ x y, f x = f y → f x ≠ origin → x = y

theorem extend_core (c : CoreMap f) (j : IsEmbedding i)
    (o : IsOpen (i '' (f ⁻¹' Ball.edgeᶜ))) :
    ∃ q : RoundThree → RoundThree, IsQuotientMap q ∧ (∀ x, q (i x) = squash (f x)) ∧
      (∀ y ∉ Set.range i, q y = north) ∧
      (∀ x y, q x = q y → x = y ∨ q x = north ∨ q x = squash origin) := by
  let q := Function.extend i (squash ∘ f) (fun _ => north)
  have a (x) : q (i x) = squash (f x) := j.injective.extend_apply _ _ _
  have b (x) (w : x ∉ Set.range i) : q x = north := Function.extend_apply' _ _ _ w
  have v : Set.EqOn q (fun _ => north) (i '' (f ⁻¹' Ball.edgeᶜ))ᶜ := by
    intro x u
    by_cases w : x ∈ Set.range i
    · obtain ⟨x,rfl⟩ := w
      exact (a x).trans ((squash_edge _).mpr (by by_contra v;exact u ⟨x,v,rfl⟩))
    exact b _ w
  have m : ContinuousOn q (Set.range i) :=
    on_range j.continuous (by rw [show q ∘ i = squash ∘ f from funext a]
                              exact squash_continuous.comp c.1)
  have p := m.union_of_isClosed (continuous_const.continuousOn.congr v)
    (isCompact_range j.continuous).isClosed o.isClosed_compl
  rw [show Set.range i ∪ (i '' (f ⁻¹' Ball.edgeᶜ))ᶜ = Set.univ from
    Set.eq_univ_of_forall (fun _ => or_iff_not_imp_right.mpr
      (fun u => Set.image_subset_range i _ (not_not.mp u))),continuousOn_univ] at p
  have s : Function.Surjective q := by
    intro y
    obtain ⟨w,rfl⟩ := squash_onto y
    obtain ⟨w,rfl⟩ := c.2.1 w
    exact ⟨_,a w⟩
  have t := IsQuotientMap.of_surjective_continuous s p
  refine ⟨q,t,a,b,?_⟩
  intro x y g
  by_cases e : q x = north
  · exact .inr (.inl e)
  obtain ⟨x,rfl⟩ := not_not.mp (mt (b x) e)
  obtain ⟨y,rfl⟩ := not_not.mp (mt (b y) (show q y ≠ north by rwa [← g]))
  rw [a,a] at g
  rw [a] at e ⊢
  by_cases h : f x = origin
  · exact .inr (.inr (congrArg _ h))
  exact .inl (congrArg i (c.2.2 x y (squash_inj g e) h))

theorem core_cellular (c : CoreMap f) (j : IsEmbedding i)
    (o : IsOpen (i '' (f ⁻¹' Ball.edgeᶜ))) : Cellular (f ⁻¹' {origin}) := by
  obtain ⟨q,h,e,l,a⟩ := extend_core c j o
  obtain ⟨p,d,r⟩ := between_poles
  intro U u t
  obtain ⟨V,v,b⟩ := j.isOpen_iff.mp u
  have g : ∀ x, q x = squash origin → x ∈ V ∩ i '' (f ⁻¹' Ball.edgeᶜ) := by
    intro x z
    obtain ⟨y,rfl⟩ := not_not.mp (mt (l x) (show q x ≠ north by rw [z];exact south_ne))
    have m := (south_iff _).mp ((e y).symm.trans z)
    refine ⟨show y ∈ i ⁻¹' V by rw [b];exact t m, y,?_,rfl⟩
    change f y ∈ Ball.edgeᶜ
    rw [m];exact origin_inside
  obtain ⟨w,n,k,m⟩ := round_cell h south_ne.symm d r a (v.inter o) g
  choose z _ b' using fun x => (k (show w x ∈ Set.range w from ⟨x,rfl⟩)).2
  have eq : i ∘ z = w := funext b'
  have y : IsOpenEmbedding z := by
    refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨j.continuous_iff.mpr (eq.symm ▸ n.continuous),?_,?_⟩
    · exact Function.Injective.of_comp (show Function.Injective (i ∘ z) by rw [eq];exact n.injective)
    intro T l
    have d := (n.isOpenMap _ l).preimage j.continuous
    rwa [← eq,Set.image_comp,Set.preimage_image_eq _ j.injective] at d
  refine ⟨z,y,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [← b]
    change i (z x) ∈ V
    rw [b']
    exact (k (show w x ∈ Set.range w from ⟨x,rfl⟩)).1
  intro x r
  obtain ⟨y,u⟩ := m (i x) (by rw [e];exact (south_iff _).mpr r)
  exact ⟨y,j.injective ((b' y).trans u)⟩

theorem one_sided (c : CoreMap f) (j : IsEmbedding i) (o : IsOpen (i '' (f ⁻¹' Ball.edgeᶜ))) :
    ∃ g : X ≃ₜ Ball, ∀ x, f x ∈ Ball.edge → g x = f x :=
  cellular_ball c.1 c.2.1 c.2.2 (core_cellular c j o)

end Jones.Arborescent.Pillow.Geometry.Brown
