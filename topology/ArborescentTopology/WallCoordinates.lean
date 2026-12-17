import ArborescentTopology.ExteriorFace

/-!
# Signed transverse coordinates on a torus in the three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Branched Charts Direct Graph

attribute [local instance] Branched.two_pos

variable {X : Type} [TopologicalSpace X] {i : Torus → X} {g : Torus ≃ₜ Torus}

def retag (F : Charts.Collar i) (j : Torus ≃ₜ Torus) : Charts.Collar (i ∘ j) where
  put := F.put ∘ Prod.map id j
  embed := F.embed.comp (IsEmbedding.id.prodMap j.isEmbedding)
  wall t := F.wall _
  near t := by
    filter_upwards [F.near (j t)] with x k
    obtain ⟨⟨s,a⟩,rfl⟩ := k
    exact ⟨(s,j.symm a),congrArg F.put (Prod.ext rfl (j.apply_symm_apply _))⟩

def retagExterior (E : Realization i g) (j : Torus ≃ₜ Torus) :
    Realization (i ∘ j) (j.trans g) where
  outside := E.outside
  tube := E.tube
  joint := by
    refine ⟨E.joint.left,E.joint.right,fun x y => ?_⟩
    rw [E.joint.meet]
    constructor
    · rintro ⟨t,rfl,rfl⟩
      obtain ⟨u,rfl⟩ := j.surjective t
      exact ⟨u,rfl,rfl⟩
    rintro ⟨t,rfl,rfl⟩
    exact ⟨j t,rfl,rfl⟩
  covers := E.covers

theorem transverse [CompactSpace X] (F : Charts.Collar i) (E : Realization i g) :
    ∃ w : Charts.full.bands.Space → RoundThree, IsEmbedding w ∧
      (∀ t, w (Charts.full.bands.left (Charts.atWall t)) = E.outside (i t)) ∧
      (∀ t, Set.range w ∈ 𝓝 (E.outside (i t))) ∧
      ∀ z, w z ∈ Set.range E.outside ↔ (cylinder z).2 ≤ 0 := by
  let G := retag modelCollar (seam.symm.trans g)
  have m (t) : G.put (Charts.atWall (seam t)) = wall (g t) := by
    rw [Charts.atWall,G.wall,Function.comp_apply,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  have h : Joint Charts.full.bands.l Charts.full.bands.r (E.outside ∘ F.put) (E.tube ∘ G.put) := by
    refine ⟨E.joint.left.comp F.embed,E.joint.right.comp G.embed,fun x y => ?_⟩
    simp only [Function.comp_apply,E.joint.meet]
    constructor
    · rintro ⟨t,a,b⟩
      exact ⟨t,F.embed.injective (a.trans (F.wall t).symm),
        G.embed.injective (b.trans (m t).symm)⟩
    rintro ⟨t,rfl,rfl⟩
    exact ⟨t,F.wall _,m _⟩
  obtain ⟨w,j,l,r⟩ := (ports Charts.full.bands).map h Charts.full.bands.sides
  refine ⟨w,j,fun t => (l _).trans (congrArg E.outside (F.wall t)),?_,?_⟩
  · intro t
    have d (x) (e : E.outside x = E.outside (i t)) :
        ∀ᶠ u in 𝓝 x, u ∈ Set.range F.put := E.joint.left.injective e ▸ F.near t
    have b (x) (e : E.tube x = E.outside (i t)) :
        ∀ᶠ u in 𝓝 x, u ∈ Set.range G.put := by
      have n := E.joint.right.injective (e.trans (E.on_wall t))
      rw [n]
      exact (show Set.range G.put ∈ 𝓝 (wall (g t)) by
        simpa only [Function.comp_apply,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
          using G.near (seam t))
    filter_upwards [Periods.nearby E.joint.left.continuous.isClosedMap d,
      Periods.nearby E.joint.right.continuous.isClosedMap b] with y a c
    rcases E.covers y with ⟨x,rfl⟩|⟨x,rfl⟩
    · obtain ⟨z,rfl⟩ := a x rfl
      exact ⟨_,l z⟩
    obtain ⟨z,rfl⟩ := c x rfl
    exact ⟨_,r z⟩
  intro z
  rcases Charts.full.bands.sides z with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact iff_of_true ⟨_,(l x).symm⟩ (sub_nonpos.mpr x.1.prop.2)
  rw [r,Function.comp_apply]
  change _ ↔ 1-x.1.val ≤ 0
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨t,_,p⟩ := (E.joint.meet _ _).mp e
    rw [G.embed.injective (p.trans (m t).symm)]
    exact (sub_self (1:ℝ)).le
  intro b
  have n : x = Charts.atWall x.2 := Prod.ext (Subtype.ext (le_antisymm x.1.prop.2 (sub_nonpos.mp b))) rfl
  rw [E.meets,n,Charts.atWall,G.wall]
  exact ⟨_,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Brown
