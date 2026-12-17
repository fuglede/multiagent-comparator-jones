import ArborescentTopology.PairedArc
import ArborescentTopology.BraidPairs

/-!
# Both pieces of a collared cut of the round unknot are straight
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball SumBall Direct Comparison
open Weave (Pairs)

variable {A B : Set Ball} {K L M : Set RoundThree}

theorem equator_meridian : Pairs (Equator : Set RoundThree) meridian := by
  let f (x : RoundThree) : RoundThree := ⟨exchangePlanes x.val,by
    rw [Three.round_iff]
    have v := (Three.round_iff _).mp x.prop
    unfold squares at v
    change x.val.1.2^2 + x.val.2^2 + x.val.1.1.1^2 + x.val.1.1.2^2 = 1
    linarith⟩
  have c : Continuous f := (exchangePlanes.continuous.comp continuous_subtype_val).subtype_mk _
  have t : Function.Involutive f := fun _ => rfl
  let e : RoundThree ≃ₜ RoundThree := ⟨⟨f,f,t,t⟩,c,c⟩
  refine ⟨e,?_⟩
  ext x
  rw [Screen.in_image]
  change x.val.1.1.1 = 0 ∧ x.val.1.1.2 = 0 ↔ x.val.1.1 = 0
  rw [Prod.ext_iff];rfl

theorem paired_straight {i : Ball → RoundThree} (s : StandardNear A poles) (j : IsEmbedding i)
    (o : IsOpen (i '' Ball.edgeᶜ)) (h : Pairs K (Equator : Set RoundThree))
    (ip : ∀ x, x ∉ Ball.edge → (i x ∈ K ↔ x ∈ A)) : Relative A rays := by
  obtain ⟨e,d⟩ := h.trans equator_meridian
  refine meridian_straight s (e.isEmbedding.comp j) (by rw [Set.image_comp]; exact e.isOpenMap _ o) ?_
  intro x b
  rw [Function.comp_apply,← d,Screen.in_image,Homeomorph.symm_apply_apply,ip x b]

theorem half_open (i : Bool) : IsOpen (hemi i '' Ball.edgeᶜ) := by
  have j : hemi i '' Ball.edgeᶜ = (Set.range (hemi (!i)))ᶜ := by
    ext x
    constructor
    · rintro ⟨y,a,rfl⟩ ⟨z,e⟩
      exact a ((mem_edge _).mpr ((hemi_eq.mp e.symm).2.resolve_left (by cases i <;> decide)))
    intro h
    have d : x ∈ Set.range (hemi false) ∨ x ∈ Set.range (hemi true) :=
      hemisphere_span (Homeomorph.refl _) x
    have t : x ∈ Set.range (hemi i) := by
      cases i
      · exact d.resolve_right h
      exact d.resolve_left h
    obtain ⟨y,rfl⟩ := t
    exact ⟨y,fun a => h ⟨y,hemi_eq.mpr ⟨rfl,.inr ((mem_edge _).mp a)⟩⟩,rfl⟩
  rw [j]
  exact (isCompact_range (hemi_embed _).continuous).isClosed.isOpen_compl

theorem cut_unknot (a : StandardNear A poles) (b : StandardNear B poles)
    (h : Pairs (halves A B) (Equator : Set RoundThree)) : Relative A rays ∧ Relative B rays :=
  ⟨paired_straight a (hemi_embed false) (half_open false) h (fun x _ => left_piece a b x),
   paired_straight b (hemi_embed true) (half_open true) h (fun x _ => right_piece a b x)⟩

theorem diameter_pair : Pairs (halves rays rays) (Equator : Set RoundThree) := by
  let g := ProductSphere.toRound.symm.trans side_chart.choose
  have r : g '' (Equator : Set RoundThree) = halves rays rays := by
    ext x
    obtain ⟨p,rfl⟩ := side_chart.choose.surjective x
    obtain ⟨i,y,rfl⟩ := sides_all p
    have d := side_chart.choose_spec i y
    rw [Screen.in_image]
    change ProductSphere.toRound (side_chart.choose.symm (side_chart.choose (radialSide i y))) ∈
      (Equator : Set RoundThree) ↔ _
    rw [Homeomorph.symm_apply_apply,ProductSphere.equator,side_fixed,d]
    constructor
    · intro t
      cases i
      · exact .inl ⟨_,t,rfl⟩
      exact .inr ⟨_,t,rfl⟩
    rintro (⟨z,t,h⟩|⟨z,t,h⟩) <;> exact (hemi_eq.mp h).1 ▸ t
  exact Pairs.symm ⟨g,r⟩

theorem straight_pair (h : Relative A rays) : Pairs (halves A rays) (Equator : Set RoundThree) := by
  refine Pairs.trans ?_ diameter_pair
  rw [halves_round,halves_round]
  exact Pairs.ambient ((link_relative h (Relative.refl _)).transport Three.round)

theorem unknot_summands (k : Pairs K (Equator : Set RoundThree)) (h : BallSum K L M) :
    Pairs L (Equator : Set RoundThree) ∧ Pairs M (Equator : Set RoundThree) := by
  obtain ⟨_,A,B,e,f,g,a,b,d,i,j⟩ := h
  obtain ⟨s,t⟩ := cut_unknot a b ((show Pairs (halves A B) K from ⟨e,d⟩).trans k)
  exact ⟨(straight_pair s).symm.trans ⟨f,i⟩ |>.symm,(straight_pair t).symm.trans ⟨g,j⟩ |>.symm⟩

end Jones.Arborescent.Pillow.Geometry.Brown
