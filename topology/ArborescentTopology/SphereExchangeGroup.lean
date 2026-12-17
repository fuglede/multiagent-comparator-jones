import ArborescentTopology.SphereAxes

/-!
# Fundamental groups of exchanged covers and of the diameter cap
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

open Holonomy

def signedHeight (x : RoundThree) := -(Three.round.symm x).val.2

theorem height_sides (z : RoundThree) :
    (signedHeight z ≤ 0 → z ∈ Set.range (hemi false)) ∧
    (0 ≤ signedHeight z → z ∈ Set.range (hemi true)) := by
  obtain ⟨x,rfl⟩ := Three.round.surjective z
  obtain ⟨i,u,p,rfl⟩ := cone_onto x
  rw [signedHeight,Homeomorph.symm_apply_apply]
  have e : hemi i (pt u p) = Three.round (Three.cone i u p) := by
    rw [hemi,Function.comp_apply,hem_pt]
  cases i
  · refine ⟨fun _ => ⟨_,e⟩,fun h => ?_⟩
    change 0 ≤ -(1-(u:ℝ)) at h
    obtain rfl : u = 1 := Subtype.ext (show (u:ℝ) = 1 by linarith [u.prop.2])
    exact ⟨_,(hemi_wall p).symm.trans e⟩
  refine ⟨fun h => ?_,fun _ => ⟨_,e⟩⟩
  change - -(1-(u:ℝ)) ≤ 0 at h
  obtain rfl : u = 1 := Subtype.ext (show (u:ℝ) = 1 by linarith [u.prop.2])
  exact ⟨_,(hemi_wall p).trans e⟩

theorem ball_local : LocalExtension Ball :=
  (diamond_extension.prod interval_extension).retract blockBall.symm.continuous
    blockBall.continuous blockBall.symm_apply_apply

theorem simple_ball : SimplyConnectedSpace Ball := by
  have := ball_connected
  have := ball_local.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Ball)
  exact Holonomy.simply_connected ball_local (fun h => ball_trivial h)

def diameter_half (i : Bool) : Ball ≃ₜ sideOf surfaceMap i :=
  (side_embed i).toHomeomorph.trans (Homeomorph.setCongr (Set.ext fun z => (surface_side z i).symm))

theorem diameter_local (i : Bool) : LocalExtension (sideOf surfaceMap i) :=
  ball_local.retract (diameter_half i).continuous (diameter_half i).symm.continuous
    (diameter_half i).apply_symm_apply

theorem diameter_simple (i : Bool) : SimplyConnectedSpace (sideOf surfaceMap i) := by
  have := simple_ball
  have := side_compact surface_cover i
  have := (diameter_half i).surjective.pathConnectedSpace (diameter_half i).continuous
  obtain ⟨x⟩ := (inferInstance : Nonempty Ball)
  obtain ⟨e⟩ := Alexander.loop_equivalence (diameter_half i) x
  exact simple_at e.surjective.subsingleton

def reference (v : d < 1) : Bridge surfaceMap invol d :=
  ⟨v,Subtype.val,IsEmbedding.subtypeVal,fun _ => rfl,fun _ => rfl⟩

variable [CompactSpace W] [T2Space W] [CompactSpace W'] [T2Space W']

include k l in
theorem exchange_extension (s : LocalExtension (sideOf r false)) (t : LocalExtension (sideOf r' true)) :
    LocalExtension (crossingSphere a b).Space := by
  have := side_compact k false
  have := side_compact l true
  have v : Continuous (signedHeight ∘ crossedMap a b) :=
    (show Continuous signedHeight by unfold signedHeight;fun_prop).comp (crossed_continuous a b k l)
  exact extend_sewn s t boundary_extension v
    (fun z h => (crossed_sides a b k l z).1.mp ((height_sides _).1 h))
    (fun z h => (crossed_sides a b k l z).2.mp ((height_sides _).2 h))

theorem exchange_free {J : Set RoundThree} (h : J.Nonempty)
    (m : BranchMap (crossedMap a b) (crossedDeck a b k l) J)
    [ConnectedSpace (sideOf r false)] [ConnectedSpace (sideOf r' true)]
    (s : LocalExtension (sideOf r false)) (t : LocalExtension (sideOf r' true)) (o : Boundary) :
    PathConnectedSpace (crossingSphere a b).Space ∧
    Nonempty (FreeJoin (FundamentalGroup _ (a.edge false o)) (FundamentalGroup _ (b.edge true o))
      (FundamentalGroup _ ((crossingSphere a b).left (a.edge false o)))) := by
  have := side_compact k false
  have := side_compact l true
  have := round_connected
  have := m.connected h
  have u := exchange_extension a b k l s t
  have := u.local_paths
  have y := PathConnectedSpace.of_locallyPathConnectedSpace (X := (crossingSphere a b).Space)
  exact ⟨y,sphere_seam (a.edge_embed _) (b.edge_embed _) (ports (crossingSphere a b))
    (crossingSphere a b).sides s t u o⟩

end Jones.Arborescent.Pillow.Geometry.Comparison
