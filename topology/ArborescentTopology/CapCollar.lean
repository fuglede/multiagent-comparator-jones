import ArborescentTopology.CommonCap

/-!
# The inverse image of the cutting sphere carries the marked torus and an equivariant collar
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Extremal
attribute [local irreducible] Ball.pt hem

variable {K : Set RoundThree}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {s : Y → RoundThree} {ρ : Y → Y}

theorem standard_band {U : Set RoundThree} (o : IsOpen U) (v : ∀ p, hemi false (pt 1 p) ∈ U) :
    ∃ b : Band → Solid, IsEmbedding b ∧ (∀ t, b (atWall t) = wall t) ∧
      (∀ z, b (reflectBand z) = swap (b z)) ∧ (∀ z, hemi false (solidMap (b z)) ∈ U) ∧
      ∀ t, Set.range (solidMap ∘ b) ∈ 𝓝 (pt 1 (forget t)) := by
  let f := hemi false ∘ solidMap ∘ bandPoint
  have c : Continuous f :=
    (hemi_embed false).continuous.comp
      (Branched.horizontal.quotient.continuous.comp band_embedding.continuous)
  have a (t) : f (atWall t) ∈ U := by
    change hemi false (solidMap (bandPoint (1,t))) ∈ U
    rw [band_wall,show solidMap (wall t) = _ from standard.over t]
    exact v _
  obtain ⟨g,⟨h,u⟩,k,p,q,m⟩ :=
    subband_param (U := f ⁻¹' U) (fun t => c.continuousAt (o.mem_nhds (a t)))
  refine ⟨bandPoint ∘ g,band_embedding.comp k,?_,?_,m,?_⟩
  · intro t
    rw [Function.comp_apply,p]
    exact band_wall t
  · intro z
    have e : g (reflectBand z) = reflectBand (g z) := by rw [u];rfl
    simp only [Function.comp_apply,e,band_reflect]
  intro t
  have b : Set.range (bandPoint ∘ g) ∈ 𝓝 (bandPoint (atWall t)) := by
    apply near_comp band_embedding _ (q t)
    rw [show bandPoint (atWall t) = wall t from band_wall t]
    exact modelCollar.near t
  have d := Branched.horizontal.openMap.image_mem_nhds b
  rw [show bandPoint (atWall t) = wall t from band_wall t,
    show solidMap (wall t) = _ from standard.over t] at d
  rw [Set.range_comp solidMap]
  exact d

theorem cap_collar {U : Set RoundThree} (o : IsOpen U) (v : ∀ p, hemi false (pt 1 p) ∈ U)
    (u : ∀ z ∈ U, z ∈ closeCap flat ↔ z ∈ K) (d : BranchMap s ρ K) (j : Standard ρ) :
    ∃ (i : Band → Y) (f : Band → Ball), IsEmbedding i ∧
      (∀ z, s (i z) = hemi false (f z)) ∧ (∀ z, i (reflectBand z) = ρ (i z)) ∧
      (∀ t, f (atWall t) = pt 1 (forget t)) ∧ ∀ t, Set.range f ∈ 𝓝 (f (atWall t)) := by
  obtain ⟨b,k,e,t,r,n⟩ := standard_band o v
  obtain ⟨F,m⟩ := Direct.axial_cap (v := ⟨0,1⟩) ⟨0,1,rfl⟩
  let P := filling standard F.cover
  let C := round_cover standard F.cover
  let R := filling_match standard F.cover
  let l := P.left ∘ b
  have w (z) : (Three.round ∘ R.map) (l z) = hemi false (solidMap (b z)) := rfl
  have h (z) : l (reflectBand z) = R.deck (l z) :=
    (congrArg P.left (t z)).trans (R.deck_left _).symm
  have y (t) : solidMap (b (atWall t)) = pt 1 (forget t) := by
    rw [e];exact standard.over _
  have g := (hemi_embed false).continuous.comp edge_embedding.continuous
  obtain ⟨i,p,q,f⟩ := lift_band (colors C) (colors d) (standard_axial.close m) j
    o u (P.left_embedding.comp k) r h g v pillow.quotient.continuous
    (fun z => by rw [w,y];rfl)
  exact ⟨i,solidMap ∘ b,p,q,f,y,fun z => by rw [show (solidMap ∘ b) _ = _ from y z];exact n z⟩

end Jones.Arborescent.Pillow.Geometry.Comparison
