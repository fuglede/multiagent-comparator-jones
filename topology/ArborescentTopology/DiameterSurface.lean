import ArborescentTopology.BallFactors

/-!
# The two hemispheres in the product model of the round unknot cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L : Set RoundThree}

def exchangePlanes : Four ≃ₜ Four :=
  let f : Four → Four := fun p => (((p.1.2,p.2),p.1.1.1),p.1.1.2)
  have c : Continuous f := by unfold f;fun_prop
  ⟨⟨f,f,fun _ => rfl,fun _ => rfl⟩,c,c⟩

def reorder : Model ≃ₜ Surface :=
  poly.transport ProductSphere.shape exchangePlanes (by intro t h x;rfl)

theorem reordered (p : Model) :
    ∃ c : ℝ, 0 < c ∧ (first (reorder p)).val.2 = c * p.val.2 ∧
      (second (reorder p)).val = c • p.val.1.1 :=
  ⟨(ProductSphere.shape.length (exchangePlanes p.val))⁻¹,
    inv_pos.mpr (ProductSphere.shape.positive _ (fun h => Measure.nonzero p
      (exchangePlanes.injective (h.trans (show (0:Four) = exchangePlanes 0 from rfl))))),rfl,rfl⟩

def radialSide (i : Bool) : Ball → Surface :=
  reorder ∘ hem i ∘ coneMap polarMark

theorem side_embed (i : Bool) : IsEmbedding (radialSide i) :=
  reorder.isEmbedding.comp ((hem_embedding i).comp (coneMap polarMark).isEmbedding)

theorem side_eq {i j : Bool} {x y : Ball} :
    radialSide i x = radialSide j y ↔ hemi i x = hemi j y := by
  simp only [radialSide,Function.comp_apply,reorder.injective.eq_iff,hem_eq,
    (coneMap polarMark).injective.eq_iff,hemi_eq]
  rw [← mem_edge,← mem_edge]
  obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
  rw [coneMap_pt]
  have h (z) : pt r z ∈ Ball.edge ↔ r = 1 := (level_pt r z).congr_left
  rw [h,h]

theorem sides_all (w : Surface) : ∃ i x, radialSide i x = w := by
  obtain ⟨z,rfl⟩ := reorder.surjective w
  obtain ⟨⟨i,x⟩,rfl⟩ := stitch_onto z
  obtain ⟨y,rfl⟩ := (coneMap polarMark).surjective x
  exact ⟨i,y,rfl⟩

theorem side_sign (i : Bool) (x : Ball) :
    ∃ c : ℝ, 0 < c ∧ (first (radialSide i x)).val.2 =
      c * (if i then -(1-(level x:ℝ)) else 1-(level x:ℝ)) := by
  obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
  rw [radialSide,Function.comp_apply,Function.comp_apply,coneMap_pt,hem_pt,level_pt]
  obtain ⟨c,l,h,_⟩ := reordered (cone i r (polarMark p))
  exact ⟨c,l,h⟩

theorem side_fixed (i : Bool) (x : Ball) :
    (second (radialSide i x)).val = (0,0) ↔ x ∈ rays := by
  rw [← polar_axis]
  change _ ↔ blockBall (coneMap polarMark x) ∈ Set.range Direct.axis
  rw [ball_axis]
  let y := coneMap polarMark x
  change (second (reorder (hem i y))).val = (0,0) ↔ y.val.1 = 0
  obtain ⟨⟨r,p⟩,d⟩ := pt_onto y
  rw [← d,hem_pt]
  obtain ⟨c,l,_,b⟩ := reordered (cone i r p)
  have z : (0:Plane) = (0,0) := rfl
  rw [b,← z,smul_eq_zero,or_iff_right l.ne']
  have v : (sphere p).val = (radius (direction p).val)⁻¹ • (direction p).val := by
    change scale (direction p).val (radius (direction p).val) = _
    simp [scale,div_eq_inv_mul]
    rfl
  have n : (direction p).val ≠ 0 := by
    intro e
    have := (direction p).prop
    rw [e] at this
    norm_num [gauge] at this
  unfold pt
  change (r:ℝ) • (direction p).val.1 = 0 ↔ (r:ℝ) • (sphere p).val.1 = 0
  rw [v]
  simp [smul_eq_zero,(radius_nonzero n).ne']

theorem in_side (w : Surface) (i : Bool) :
    w ∈ Set.range (radialSide i) ↔
      (if i then (first w).val.2 ≤ 0 else 0 ≤ (first w).val.2) := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨c,l,h⟩ := side_sign i x
    rw [h]
    have v := sub_nonneg.mpr (level x).prop.2
    cases i
    · exact mul_nonneg l.le v
    exact mul_nonpos_of_nonneg_of_nonpos l.le (neg_nonpos.mpr v)
  obtain ⟨j,x,rfl⟩ := sides_all w
  intro t
  refine ⟨x,side_eq.mpr (hemi_eq.mpr ⟨rfl,?_⟩)⟩
  by_cases z : i = j
  · exact .inl z
  obtain ⟨c,l,h⟩ := side_sign j x
  apply Or.inr
  apply (mem_edge _).mp
  change level x = 1
  apply Subtype.ext
  change (level x:ℝ) = 1
  have v := mul_nonneg l.le (sub_nonneg.mpr (level x).prop.2)
  have f : c * (1-(level x:ℝ)) = 0 := by
    cases i <;> cases j <;> simp only [Bool.false_eq_true,ite_true,ite_false] at h t z <;>
      first | contradiction | linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left l.ne')).symm

theorem side_chart : ∃ e : Surface ≃ₜ RoundThree, ∀ i x, e (radialSide i x) = hemi i x := by
  let f : Bool × Ball → Surface := fun z => radialSide z.1 z.2
  have k : IsQuotientMap f := by
    apply IsQuotientMap.of_surjective_continuous _
      (continuous_prod_of_discrete_left.mpr side_embed_cont)
    intro w
    obtain ⟨i,x,t⟩ := sides_all w
    exact ⟨(i,x),t⟩
  obtain ⟨e,h⟩ := common_quotient k
    (Three.round.isQuotientMap.comp stitch_quotient) (fun _ _ => side_eq)
  exact ⟨e,fun i x => h (i,x)⟩
where
  side_embed_cont (i) := (side_embed i).continuous

def surfaceMap := side_chart.choose ∘ project

theorem surface_cover : BranchMap surfaceMap invol (halves rays rays) := by
  let g := ProductSphere.toRound.symm.trans side_chart.choose
  have r : g '' Equator = halves rays rays := by
    ext x
    obtain ⟨p,rfl⟩ := side_chart.choose.surjective x
    obtain ⟨i,y,rfl⟩ := sides_all p
    have d := side_chart.choose_spec i y
    rw [Screen.in_image]
    change ProductSphere.toRound (side_chart.choose.symm (side_chart.choose (radialSide i y))) ∈
      Equator ↔ _
    rw [Homeomorph.symm_apply_apply,ProductSphere.equator,side_fixed,d]
    constructor
    · intro t
      cases i
      · exact .inl ⟨_,t,rfl⟩
      exact .inr ⟨_,t,rfl⟩
    rintro (⟨z,t,h⟩|⟨z,t,h⟩) <;> exact (hemi_eq.mp h).1 ▸ t
  have v := ProductSphere.cover.transport g
  have d : g ∘ (ProductSphere.toRound ∘ project) = surfaceMap := by
    funext p
    simp [surfaceMap,g]
  rwa [d,r] at v

theorem surface_side (p : Surface) (i : Bool) :
    surfaceMap p ∈ Set.range (hemi i) ↔ p ∈ Set.range (radialSide i) := by
  have t : hemi i = side_chart.choose ∘ radialSide i := funext fun x => (side_chart.choose_spec i x).symm
  rw [t,Set.range_comp,surfaceMap,Function.comp_apply,Screen.in_image,
    Homeomorph.symm_apply_apply,in_side,in_side]
  rfl

end Jones.Arborescent.Pillow.Geometry.Comparison
