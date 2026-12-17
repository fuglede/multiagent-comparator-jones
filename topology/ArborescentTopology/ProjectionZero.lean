import ArborescentTopology.EquatorialCover

/-!
# Detection of zero crossings among arbitrary spherical projections
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Direct

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}

theorem Projection.simple (a : Projection K 0) (h : BranchMap r τ K)
    (j : Standard τ) (u : IsConnected K) : SimplyConnectedSpace W := by
  have := round_manifold.compact
  obtain ⟨e,k⟩ := a.flatten (isOpen_compl_iff.mp (complement_open h)).isCompact
  exact equatorial_simple (h.transport e) j (u.image e e.continuous.continuousOn) k

theorem HasProjection.simple (a : HasProjection K 0) (h : BranchMap r τ K)
    (j : Standard τ) (u : IsConnected K) : SimplyConnectedSpace W := by
  obtain ⟨L,⟨H,_,e⟩,t⟩ := a
  rw [← e] at t
  exact t.simple (h.transport _) j (u.image _ (H.atTime 1).continuous.continuousOn)

theorem zero_unknot (P : Presentation K) (u : IsConnected K) (a : HasProjection K 0) :
    Unknotted K := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  exact (Graph.cover_simple_iff P d j).mp (a.simple d j u)

theorem projection_zero (h : Unknotted K) : HasProjection K 0 :=
  (closed_projection .horizontal .vertical).pre (h.trans Trimming.empty.symm)

theorem crossings_zero_iff (P : Presentation K) (u : IsConnected K) :
    crossings K = 0 ↔ Unknotted K := by
  constructor
  · intro l
    exact zero_unknot P u (l ▸ (minimum P).1)
  exact fun h => Nat.eq_zero_of_le_zero (projection_zero h).bound

theorem crossings_positive (P : Presentation K) (u : IsConnected K)
    (h : ¬ Unknotted K) : 0 < crossings K :=
  Nat.pos_of_ne_zero (mt (crossings_zero_iff P u).mp h)

theorem conway_zero_iff (P : Presentation K) (u : IsConnected K) :
    conwayMin K = 0 ↔ Unknotted K := by
  refine ⟨fun h => zero_unknot P u (h ▸ (conway_projection P).1),?_⟩
  intro a
  have e := (BallFactors.empty a).minimum P
  omega

theorem spherical_lower (P : Presentation K) {n : ℤ} (a : BallFactors K n) (v : 0 < n) :
    0 < crossings K ∧ crossings K ≤ conwayMin K ∧ (conwayMin K:ℤ) = 10*n := by
  have f := a.counts P
  exact ⟨crossings_positive P f.cover.1.connected (fun h => v.ne' (f.criterion.1.mpr h)),
    (conway_projection P).2,(a.minimum P).1⟩

end Jones.Arborescent.Pillow.Geometry.Screen
