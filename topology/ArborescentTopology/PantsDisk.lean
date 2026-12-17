import ArborescentTopology.AnnulusCharts

/-!
# Two disjoint interior disks in the meridian disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

/-- The two halves of the solid are products in the fibre coordinate. -/
def patch (i : Bool) (x : Diamond) := (part i (x,0)).1

theorem part_product (i : Bool) (x : Diamond) (a : Angle) :
    part i (x,a) = (patch i x,a) := by
  obtain ⟨b,s,r,rfl⟩ := meridian_onto x
  have k (v : Angle) :
      part i (meridian b s r,v) = (meridian b (SumBall.scale i s) r,v) := by
    have e := part_point i b s r (turnAngle b v)
    cases b <;> simpa [point,turnAngle] using e
  rw [k,patch,k]

theorem patch_embedding (i : Bool) : IsEmbedding (patch i) := by
  have c : Continuous (patch i) :=
    ((part_embedding i).continuous.comp (continuous_id.prodMk continuous_const)).fst
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro x y h
  have t : part i (x,0) = part i (y,0) := by rw [part_product,part_product,h]
  exact congrArg Prod.fst ((part_embedding i).injective t)

theorem patch_cross {i j : Bool} {x y : Diamond}
    (h : patch i x = patch j y) (k : i ≠ j) : SumBall.norm x.val = 1 ∧ SumBall.norm y.val = 1 := by
  have t : part i (x,0) = part j (y,0) := by rw [part_product,part_product,h]
  cases i <;> cases j
  · exact (k rfl).elim
  · obtain ⟨z,l,r⟩ := (part_meet ..).mp t
    exact ⟨(wall_iff (x,0)).mp ⟨_,l.symm⟩,(wall_iff (y,0)).mp ⟨_,r.symm⟩⟩
  · obtain ⟨z,l,r⟩ := (part_meet ..).mp t.symm
    exact ⟨(wall_iff (x,0)).mp ⟨_,r.symm⟩,(wall_iff (y,0)).mp ⟨_,l.symm⟩⟩
  exact (k rfl).elim

theorem patch_boundary {i : Bool} {x : Diamond} (h : SumBall.norm (patch i x).val = 1) :
    SumBall.norm x.val = 1 := by
  obtain ⟨t,e⟩ := (wall_iff (patch i x,0)).mpr h
  obtain ⟨j,z,rfl⟩ := belt_onto t
  have a : patch i x = patch j (wall (belt j z)).1 := by
    have u := part_end j z
    rw [show wall (belt j z) = ((wall (belt j z)).1,(wall (belt j z)).2) from rfl,
      part_product] at u
    exact (congrArg Prod.fst (u.trans e)).symm
  by_cases k : i = j
  · subst j
    rw [(patch_embedding i).injective a]
    exact (wall_iff _).mp ⟨_,rfl⟩
  exact (patch_cross a k).1

def hole (i : Bool) (x : Diamond) := patch i (contract half x)

theorem hole_norm (x : Diamond) :
    SumBall.norm (contract half x).val = SumBall.norm x.val / 2 := by
  rw [norm_contract];change (1/2:ℝ) * _ = _;ring

theorem hole_embedding (i : Bool) : IsEmbedding (hole i) := by
  have c : Continuous (contract half) := contract_continuous.comp
    (continuous_const.prodMk continuous_id)
  exact (patch_embedding i).comp
    (c.isClosedEmbedding (contract_injective (by change (1/2:ℝ) ≠ 0;norm_num))).isEmbedding

theorem hole_disjoint (x y : Diamond) : hole false x ≠ hole true y := by
  intro a
  have t := (patch_cross (i:=false) (j:=true) a (by decide)).1
  rw [hole_norm] at t
  linarith [(norm_bounds x).2]

theorem hole_inside (i : Bool) (x : Diamond) : SumBall.norm (hole i x).val < 1 := by
  apply lt_of_le_of_ne (norm_bounds _).2
  intro a
  have t := patch_boundary (i:=i) (x:=contract half x) a
  rw [hole_norm] at t
  linarith [(norm_bounds x).2]

end Jones.Arborescent.Pillow.Geometry.Graph
