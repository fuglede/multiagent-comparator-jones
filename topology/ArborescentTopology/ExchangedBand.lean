import ArborescentTopology.SphereExchange

/-!
# A common sphere neighborhood in the cover after exchanging halves
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L : Set RoundThree}

variable {d : I} {W : Type} [TopologicalSpace W] {r : W → RoundThree} {τ : W → W}

variable {W' : Type} [TopologicalSpace W'] {r' : W' → RoundThree} {τ' : W' → W'}

variable (a : Bridge r τ d) (b : Bridge r' τ' d) (k : BranchMap r τ K) (l : BranchMap r' τ' L)

def atSide (d : I) (i : Bool) := {z : thick d | surfaceMap z.val ∈ Set.range (hemi i)}

theorem atSide_closed (d : I) (i : Bool) : IsClosed (atSide d i) :=
  (side_closed surface_cover i).preimage continuous_subtype_val

theorem atSide_all (z : thick d) : z ∈ atSide d false ∨ z ∈ atSide d true :=
  hemisphere_span (Homeomorph.refl _) (surfaceMap z.val)

def Bridge.at (i : Bool) (z : thick d) (h : z ∈ atSide d i) : sideOf r i :=
  ⟨a.put z,by change r (a.put z) ∈ Set.range (hemi i); rw [a.over];exact h⟩

theorem agree_crossed (z : thick d) (h : z ∈ atSide d false) (f : z ∈ atSide d true) :
    (crossingSphere a b).left (a.at false z h) =
      (crossingSphere a b).right (b.at true z f) := by
  obtain ⟨p,e⟩ := (median_iff z.val).mp ⟨h,f⟩
  have v : z = medianPoint d p := Subtype.ext e.symm
  subst z
  exact (crossingSphere a b).seam p

theorem crossed_put :
    ∃ f : thick d → (crossingSphere a b).Space,
      (∀ z h, f z = (crossingSphere a b).left (a.at false z h)) ∧
        ∀ z h, f z = (crossingSphere a b).right (b.at true z h) := by
  have v (z : thick d) : ∃ w,
      (∀ h, w = (crossingSphere a b).left (a.at false z h)) ∧
        ∀ h, w = (crossingSphere a b).right (b.at true z h) := by
    rcases atSide_all z with h|h
    · exact ⟨_,fun _ => rfl,agree_crossed a b z h⟩
    exact ⟨_,fun j => (agree_crossed a b z j h).symm,fun _ => rfl⟩
  choose f s t using v
  exact ⟨f,s,t⟩

def joinedBand := (crossed_put a b).choose

theorem joined_over (z : thick d) : crossedMap a b (joinedBand a b z) = surfaceMap z.val := by
  rcases atSide_all z with h|h
  · rw [joinedBand,(crossed_put a b).choose_spec.1 z h]
    exact a.over _
  rw [joinedBand,(crossed_put a b).choose_spec.2 z h]
  exact b.over _

theorem joined_inj : Function.Injective (joinedBand a b) := by
  intro x y e
  have t := (joined_over a b x).symm.trans ((congrArg (crossedMap a b) e).trans (joined_over a b y))
  unfold joinedBand at e
  rcases atSide_all x with h|h
  · have u : y ∈ atSide d false := by change surfaceMap y.val ∈ Set.range (hemi false);rw [← t]; exact h
    rw [(crossed_put a b).choose_spec.1 x h,(crossed_put a b).choose_spec.1 y u] at e
    exact a.embed.injective (congrArg Subtype.val ((crossingSphere a b).left_inj e))
  have u : y ∈ atSide d true := by change surfaceMap y.val ∈ Set.range (hemi true);rw [← t]; exact h
  rw [(crossed_put a b).choose_spec.2 x h,(crossed_put a b).choose_spec.2 y u] at e
  exact b.embed.injective (congrArg Subtype.val ((crossingSphere a b).right_inj e))

theorem joined_continuous : Continuous (joinedBand a b) := by
  have v : atSide d false ∪ atSide d true = Set.univ := Set.eq_univ_of_forall atSide_all
  rw [← continuousOn_univ,← v,continuousOn_union_iff_of_isClosed (atSide_closed ..) (atSide_closed ..)]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    let f : atSide d false → sideOf r false := fun z => a.at false z.val z.prop
    have H : Continuous f := (a.embed.continuous.comp continuous_subtype_val).subtype_mk _
    have u : (atSide d false).domRestrict (joinedBand a b) = (crossingSphere a b).left ∘ f :=
      funext fun z => (crossed_put a b).choose_spec.1 _ z.prop
    rw [u]
    exact (crossingSphere a b).left_continuous.comp H
  rw [continuousOn_iff_continuous_domRestrict]
  let f : atSide d true → sideOf r' true := fun z => b.at true z.val z.prop
  have H : Continuous f := (b.embed.continuous.comp continuous_subtype_val).subtype_mk _
  have u : (atSide d true).domRestrict (joinedBand a b) = (crossingSphere a b).right ∘ f :=
    funext fun z => (crossed_put a b).choose_spec.2 _ z.prop
  rw [u]
  exact (crossingSphere a b).right_continuous.comp H

theorem joined_swap (z : thick d) :
    joinedBand a b (onThick z) = crossedDeck a b k l (joinedBand a b z) := by
  have v (i) (h : z ∈ atSide d i) : onThick z ∈ atSide d i := by
    change surfaceMap (invol z.val) ∈ Set.range (hemi i)
    rw [surface_cover.over]
    exact h
  unfold joinedBand
  rcases atSide_all z with h|h
  · rw [(crossed_put a b).choose_spec.1 z h,(crossed_put a b).choose_spec.1 _ (v _ h),deck_l]
    exact congrArg _ (Subtype.ext (a.swap z))
  rw [(crossed_put a b).choose_spec.2 z h,(crossed_put a b).choose_spec.2 _ (v _ h),deck_r]
  exact congrArg _ (Subtype.ext (b.swap z))

def exchanged [CompactSpace W] [T2Space W] [CompactSpace W'] [T2Space W'] :
    Bridge (crossedMap a b) (crossedDeck a b k l) d := by
  have := side_compact k false
  have := side_compact l true
  exact ⟨a.bound,joinedBand a b,
    ((joined_continuous a b).isClosedEmbedding (joined_inj a b)).isEmbedding,
    joined_over a b,joined_swap a b k l⟩

end Jones.Arborescent.Pillow.Geometry.Comparison
