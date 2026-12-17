import ArborescentTopology.SeriesIrreducible

/-!
# A product collar inside any open neighborhood of a marked ball boundary
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

theorem rim_band {U : Set Ball} (o : IsOpen U) (t : ∀ p, pt 1 p ∈ U) :
    ∃ f : I × Boundary → Ball, IsEmbedding f ∧ IsOpen (f '' {z | 0 < z.1}) ∧
      (∀ p, f (1,p) = pt 1 p) ∧ Set.range f ⊆ U := by
  obtain ⟨b,h,m⟩ := SumBall.avoids_shell o.isClosed_compl (fun p e => e (t p))
  obtain ⟨a,j,k⟩ := exists_between h
  have v : 0 < 1-a.val := sub_pos.mpr k
  let r (s : I) : I := ⟨a.val+(1-a.val)*s.val,by
    constructor
    · linarith [a.prop.1,mul_nonneg v.le s.prop.1]
    linarith [mul_le_of_le_one_right v.le s.prop.2]⟩
  have l (s : I) : a ≤ r s := le_add_of_nonneg_right (mul_nonneg v.le s.prop.1)
  have g : Function.Injective r := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ v.ne' (add_left_cancel (congrArg Subtype.val e)))
  let f (z : I × Boundary) := pt (r z.1) z.2
  have c : Continuous f := pt_continuous.comp (((show Continuous r by
    unfold r;fun_prop).comp continuous_fst).prodMk continuous_snd)
  have i : Function.Injective f := by
    intro x y e
    obtain ⟨d,w⟩ := pt_eq.mp e
    exact Prod.ext (g d) (w.resolve_left
      ((lt_of_le_of_lt (show 0 ≤ b from b.prop.1) (j.trans_le (l x.1))).ne'))
  refine ⟨f,(c.isClosedEmbedding i).isEmbedding,?_,?_,?_⟩
  · have u : f '' {z | 0 < z.1} = {x | a < level x} := by
      ext x
      constructor
      · rintro ⟨⟨s,p⟩,d,rfl⟩
        change a < level (pt _ _)
        rw [level_pt]
        exact lt_add_of_pos_right _ (mul_pos v (show 0 < s.val from d))
      obtain ⟨⟨s,p⟩,rfl⟩ := pt_onto x
      change a < level (pt _ _) → _
      rw [level_pt]
      intro e
      have n := div_pos (sub_pos.mpr (show a.val < s.val from e)) v
      let z : I := ⟨(s.val-a.val)/(1-a.val),n.le,(div_le_one v).mpr
        (sub_le_sub_right s.prop.2 _)⟩
      have w : r z = s := Subtype.ext (by
        dsimp only [r,z]
        rw [mul_div_cancel₀ _ v.ne'];ring)
      exact ⟨(z,p),n,congrArg (fun r => pt r p) w⟩
    rw [u]
    exact isOpen_lt continuous_const level_continuous
  · intro p
    have d : r 1 = 1 := Subtype.ext (by simp [r])
    exact congrArg (fun r => pt r p) d
  rintro _ ⟨⟨s,p⟩,rfl⟩
  exact not_not.mp (m _ (j.trans_le (l s)) p)

theorem ball_rim {X : Type} [TopologicalSpace X] {b : Boundary → X} {U : Set Ball}
    (o : IsOpen U) (t : ∀ p, pt 1 p ∈ U)
    {i : U → X} (k : IsOpenEmbedding i) (j : ∀ p, i ⟨pt 1 p,t p⟩ = b p) :
    CollaredSide b := by
  obtain ⟨f,g,h,d,m⟩ := rim_band o t
  let r := Set.codRestrict f U (fun x => m ⟨x,rfl⟩)
  have e : IsEmbedding r := g.codRestrict _ _
  refine ⟨i ∘ r,k.toIsEmbedding.comp e,?_,fun p => ?_⟩
  · rw [Set.image_comp]
    apply k.isOpenMap
    apply o.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
    rw [← Set.image_comp]
    exact h
  exact (congrArg i (show r (1,p) = ⟨pt 1 p,t p⟩ from Subtype.ext (d p))).trans (j p)

end Jones.Arborescent.Pillow.Geometry.Brown
