import ArborescentTopology.BallRim

/-!
# Both sides of the sphere over a knot decomposition have prescribed collars
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Branched Comparison Ball Direct

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
  {d : I} {r : W → RoundThree} {τ : W → W}

theorem band_axis (i : Bool) (p : Boundary) : radialSide i (pt 1 p) = Comparison.median p :=
  congrArg Subtype.val (reference_edge (show (0:I) < 1 from zero_lt_one) i p)

theorem lifted_collar (a : Bridge r τ d) (k : BranchMap r τ K) (i : Bool) :
    CollaredSide (a.edge i) := by
  let U := {x : Ball | (d:ℝ) < girth (surfaceMap (radialSide i x))}
  have o : IsOpen U := isOpen_lt continuous_const
    (girth_continuous.comp (surface_cover.quotient.continuous.comp (side_embed i).continuous))
  have t (p) : pt 1 p ∈ U := by
    change (d:ℝ) < girth _
    rw [band_axis,median_level ((median_iff _).mpr ⟨_,rfl⟩)]
    exact a.bound
  let g (x : U) : thick d := ⟨radialSide i x.val,(show (d:ℝ) < girth (surfaceMap (radialSide i x.val)) from x.prop).le⟩
  let f (x : U) : sideOf r i :=
    a.at i (g x) ((surface_side _ _).mpr ⟨x.val,rfl⟩)
  have e : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp
    ((side_embed i).comp IsEmbedding.subtypeVal)
  have h : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp (a.embed.comp e)
  have w : Set.range f = {x : sideOf r i | (d:ℝ) < girth (r x.val)} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change (d:ℝ) < girth (r (a.put (g y)))
      rw [a.over]
      exact y.prop
    intro m
    obtain ⟨z,l⟩ := a.full k x.val (le_of_lt m)
    have b : surfaceMap z.val = r x.val := (a.over z).symm.trans (congrArg r l)
    obtain ⟨y,j⟩ := (surface_side _ i).mp (show surfaceMap z.val ∈ Set.range (hemi i)
      by rw [b];exact x.prop)
    have n : y ∈ U := by
      change (d:ℝ) < girth _
      rw [j,b]
      exact m
    exact ⟨⟨y,n⟩,Subtype.ext ((congrArg a.put (show g ⟨y,n⟩ = z from Subtype.ext j)).trans l)⟩
  have v : IsOpenEmbedding f := ⟨h,by
    rw [w]
    exact isOpen_lt continuous_const (girth_continuous.comp (k.quotient.continuous.comp continuous_subtype_val))⟩
  apply ball_rim o t v
  exact fun p => Subtype.ext (congrArg a.put
    (show g ⟨pt 1 p,t p⟩ = medianPoint d p from Subtype.ext (band_axis i p)))

omit [TopologicalSpace W] in
theorem lifted_union (r : W → RoundThree) : sideOf r false ∪ sideOf r true = Set.univ :=
  Set.eq_univ_of_forall (fun x => hemisphere_span (Homeomorph.refl _) (r x))

theorem lifted_side (a : Bridge r τ d) (k : BranchMap r τ K) (i : Bool) :
    Side a.middle (sideOf r i) := by
  apply Side.built (side_closed k _) (side_closed k (!i))
  · cases i
    · exact lifted_union _
    exact (Set.union_comm ..).trans (lifted_union _)
  · cases i
    · exact Set.ext (a.middle_iff k)
    exact (Set.inter_comm ..).trans (Set.ext (a.middle_iff k))
  intro _
  exact lifted_collar a k i

end Jones.Arborescent.Pillow.Geometry.Brown
