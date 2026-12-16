import ArborescentTopology.DoubleSphere

/-!
# The standard cover branched along the round great circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three
namespace ProductSphere

def tube (z : Solid) : Surface :=
  pack (rim z.2) z.1 (by
    rw [(rim_boundary _).mpr ⟨z.2,rfl⟩,max_eq_left (SumBall.norm_bounds _).2])

theorem tube_embedding : IsEmbedding tube := by
  have t : Continuous tube := by
    unfold tube pack
    apply Continuous.subtype_mk
    exact ((rim_continuous.comp continuous_snd).subtype_val.prodMk
      continuous_fst.subtype_val.fst).prodMk continuous_fst.subtype_val.snd
  exact (t.isClosedEmbedding fun _ _ h => Prod.ext (equal.mp h).2
    (rim_injective (equal.mp h).1)).isEmbedding

theorem tube_inside (p : Surface) (h : SumBall.norm (second p).val < 1) :
    p ∈ Set.range tube := by
  have t : SumBall.norm (first p).val = 1 :=
    ((max_eq_iff.mp (on_edge p)).resolve_right fun e => h.ne e.1).1
  obtain ⟨a,e⟩ := (rim_boundary _).mp t
  exact ⟨(second p,a),equal.mpr ⟨e,rfl⟩⟩

def rotate (z : Solid) := (oppositeDisk z.1,z.2)

theorem solid_axis (a : Angle) : Axis rotate (central,a) := by
  let f : Space → Plane × Angle := Prod.map id ((Homeomorph.addRight a) ∘ phase)
  let u (z : Plane × Angle) := (-z.1,z.2)
  have t : IsLocalHomeomorph f := local_prod IsOpenEmbedding.id.isLocalHomeomorph
    ((Homeomorph.addRight a).isLocalHomeomorph.comp circle_cover.isLocalHomeomorph)
  have e : Axis u ((0,0),a) := by
    have d := Axis.local_map (ρ := u) t (fun _ => rfl) axis_zero
    rwa [show f 0 = ((0,0),a) from Prod.ext rfl (zero_add a)] at d
  let g : Solid → Plane × Angle := Prod.map Subtype.val id
  have v : IsEmbedding g := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have n : Set.range g ∈ 𝓝 (g (central,a)) := by
    rw [show g (central,a) = ((0,0),a) from rfl,Set.range_prodMap,Set.range_id]
    refine prod_mem_nhds ?_ univ_mem
    have m : SumBall.norm (0,0) < 1 := by norm_num [SumBall.norm]
    filter_upwards [SumBall.norm_continuous.continuousAt.eventually (gt_mem_nhds m)] with z k
    exact ⟨⟨z,by unfold SumBall.norm at k;linarith⟩,rfl⟩
  exact Axis.pull v n (fun _ => rfl) e

theorem standard : Standard invol := by
  intro p h
  have t : SumBall.norm (second p).val < 1 := by
    rw [(fixed_iff p).mp h]
    norm_num [SumBall.norm]
  have n : Set.range tube ∈ 𝓝 p := by
    filter_upwards [(SumBall.norm_continuous.comp second_continuous.subtype_val).continuousAt.eventually
      (gt_mem_nhds t)] with z k
    exact tube_inside z k
  obtain ⟨⟨d,a⟩,rfl⟩ := tube_inside p t
  have j : d = central := Subtype.ext ((fixed_iff _).mp h)
  subst d
  exact Axis.push (τ := rotate) tube_embedding n (fun z => equal.mpr ⟨rfl,rfl⟩) (solid_axis a)

end ProductSphere

end Jones.Arborescent.Pillow.Geometry.Comparison
