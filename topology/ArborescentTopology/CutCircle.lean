import ArborescentTopology.FullStability

/-!
# Splitting an embedded circle by two closed sets meeting in exactly two points
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch
open Comparison (hemi hemi_eq hemi_wall hemi_embed)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K L M : Set RoundThree} {A B : Set Ball} {S T : Set X} {x y : X}

theorem interval_segment {a b : ℝ} (h : a < b) {f : ℝ → X} (c : Continuous f)
    (j : Set.InjOn f (Set.Icc a b)) : Segment (f '' Set.Icc a b) (f a) (f b) := by
  let g : I → ℝ := fun t => a + (b-a)*t
  have v (t : I) : g t ∈ Set.Icc a b := by
    unfold g
    constructor <;> nlinarith [t.prop.1,t.prop.2]
  have r : Set.range (f ∘ g) = f '' Set.Icc a b := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,v t,rfl⟩
    rintro ⟨w,⟨l,u⟩,rfl⟩
    have d := sub_pos.mpr h
    let t : I := ⟨(w-a)/(b-a),div_nonneg (sub_nonneg.mpr l) d.le,
      (div_le_one d).mpr (by linarith)⟩
    exact ⟨t,congrArg f (show g t = w by dsimp [g,t];field_simp;ring)⟩
  rw [← r]
  apply Segment.mk (c.comp (by unfold g;fun_prop)) _ (by simp [g]) (by simp [g])
  intro s t e
  have u := j (v s) (v t) e
  exact Subtype.ext (mul_left_cancel₀ (sub_pos.mpr h).ne' (add_left_cancel u))

theorem circle_intervals (h : IsCircle S) (a : x ∈ S) (b : y ∈ S) (d : x ≠ y) :
    ∃ U V, Segment U x y ∧ Segment V x y ∧ S = U ∪ V := by
  obtain ⟨f,c,rfl⟩ := h.embedding
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  obtain ⟨r,rfl⟩ := phase_quotient.surjective p
  let t := AddCircle.equivIco (2:ℝ) r q
  have z : phase t.val = q := AddCircle.coe_equivIco
  have l : r < t.val := lt_of_le_of_ne t.prop.1 fun e =>
    d (congrArg f ((congrArg phase e).trans z))
  have u := t.prop.2
  let g := f ∘ phase
  have m : Continuous g := c.continuous.comp phase_quotient.continuous
  have i : Set.InjOn g (Set.Icc r t.val) := fun _ a _ b e =>
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (Set.Icc_subset_Ico_right u a)
      (Set.Icc_subset_Ico_right u b)).mp (c.injective e)
  have j : Set.InjOn g (Set.Icc t.val (r+2)) := fun _ a _ b e =>
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (Set.Icc_subset_Ioc_left l a)
      (Set.Icc_subset_Ioc_left l b)).mp (c.injective e)
  have e : g t.val = f q := congrArg f z
  have k : g (r+2) = f (phase r) := congrArg f (phase_iff.mpr ⟨1,by norm_num⟩)
  refine ⟨_,g '' Set.Icc t.val (r+2),e ▸ interval_segment l m i,?_,?_⟩
  · have v := (interval_segment u m j).reverse
    rwa [k,e] at v
  rw [← Set.image_union,Set.Icc_union_Icc_eq_Icc l.le u.le]
  ext w
  constructor
  · rintro ⟨p,rfl⟩
    let v := AddCircle.equivIco (2:ℝ) r p
    exact ⟨v.val,Set.Ico_subset_Icc_self v.prop,congrArg f AddCircle.coe_equivIco⟩
  rintro ⟨_,_,rfl⟩
  exact ⟨_,rfl⟩

theorem segment_side {U : Set X} (p : Segment U x y) (a : IsClosed S) (b : IsClosed T)
    (h : U ⊆ S ∪ T) (j : ∀ z, z ∈ S ∩ T ↔ z = x ∨ z = y) : U ⊆ S ∨ U ⊆ T := by
  obtain ⟨f,k,rfl⟩ := p
  have inside {V : Set X} (l : V = S ∨ V = T) (t : I) (w : f t ∉ V) :
      f t ∈ f '' Set.Ioo 0 1 := by
    have e (z) (u : z = x ∨ z = y) : z ∈ V := by
      have d := (j z).mpr u
      rcases l with rfl|rfl
      · exact d.1
      exact d.2
    exact ⟨t,⟨lt_of_le_of_ne (show (0:I) ≤ t from t.prop.1)
      (by rintro rfl;exact w (e _ (.inl f.source))),
      lt_of_le_of_ne (show t ≤ (1:I) from t.prop.2)
      (by rintro rfl;exact w (e _ (.inr f.target)))⟩,rfl⟩
  by_contra! r
  obtain ⟨_,⟨s,rfl⟩,l⟩ := Set.not_subset.mp r.1
  obtain ⟨_,⟨t,rfl⟩,m⟩ := Set.not_subset.mp r.2
  obtain ⟨z,⟨v,u,rfl⟩,e⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Ioo.image f f.continuous.continuousOn) S T a b
    ((Set.image_subset_range _ _).trans h)
    ⟨f t,inside (.inr rfl) t m,(h ⟨_,rfl⟩).resolve_right m⟩
    ⟨f s,inside (.inl rfl) s l,(h ⟨_,rfl⟩).resolve_left l⟩
  rcases (j _).mp e with e|e
  · exact u.1.ne (k (e.trans f.source.symm)).symm
  exact u.2.ne (k (e.trans f.target.symm))

theorem split_circle (h : IsCircle (S ∪ T)) (a : IsClosed S) (b : IsClosed T)
    (l : ¬ S ⊆ T) (r : ¬ T ⊆ S) (d : x ≠ y)
    (j : ∀ z, z ∈ S ∩ T ↔ z = x ∨ z = y) : Segment S x y ∧ Segment T x y := by
  obtain ⟨U,V,p,q,e⟩ := circle_intervals h (.inl ((j _).mpr (.inl rfl)).1)
    (.inr ((j _).mpr (.inr rfl)).2) d
  have pair {A B} (i : Segment A x y) (k : Segment B x y) (m : S ∪ T = A ∪ B)
      (f : A ⊆ S) (g : B ⊆ T) : Segment S x y ∧ Segment T x y := by
    have H : A = S := by
      refine Set.Subset.antisymm f fun z t => ?_
      rcases m.subset (Or.inl t) with u|u
      · exact u
      rcases (j z).mp ⟨t,g u⟩ with rfl|rfl
      · exact i.endpoints.1
      exact i.endpoints.2
    have F : B = T := by
      refine Set.Subset.antisymm g fun z t => ?_
      rcases m.subset (Or.inr t) with u|u
      · rcases (j z).mp ⟨f u,t⟩ with rfl|rfl
        · exact k.endpoints.1
        exact k.endpoints.2
      exact u
    exact ⟨H ▸ i,F ▸ k⟩
  have w := segment_side p a b (e ▸ Set.subset_union_left) j
  have z := segment_side q a b (e ▸ Set.subset_union_right) j
  rcases w with i|i <;> rcases z with k|k
  · exact False.elim (r (Set.subset_union_right.trans (e.subset.trans (Set.union_subset i k))))
  · exact pair p q e i k
  · exact pair q p (e.trans (Set.union_comm ..)) k i
  exact False.elim (l (Set.subset_union_left.trans (e.subset.trans (Set.union_subset i k))))

theorem segment_pull {f : X → Y} (c : IsEmbedding f) (p : Segment (f '' S) (f x) (f y)) :
    Segment S x y := by
  obtain ⟨g,i,t⟩ := p
  have v (s : I) := (show g s ∈ f '' S by rw [← t]; exact ⟨s,rfl⟩)
  choose q u e using v
  have l : Continuous q := c.continuous_iff.mpr (by rw [show f ∘ q = g from funext e];exact g.continuous)
  have w : Set.range q = S := by
    apply Set.image_injective.mpr c.injective
    rw [← Set.range_comp,show f ∘ q = g from funext e,t]
  rw [← w]
  exact Segment.mk l (fun s t h => i (by rw [← e,← e,h]))
    (c.injective ((e _).trans g.source)) (c.injective ((e _).trans g.target))

end Jones.Arborescent.Pillow.Geometry.Direct
