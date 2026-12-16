import ArborescentTopology.CrossingBand

/-!
# A push-off of the band core on a specified side
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ribbon

open Topology unitInterval Patch SumBall Diagram

attribute [local irreducible] SumBall.slice Ball.pt

/-- A small displacement with positive transverse component and a
longitudinal offset so the end projections are distinct. -/
def offset (v : Plane) : Plane := ((4*v.1-v.2)/32,(v.1+4*v.2)/32)

theorem offset_pos (v : Plane) (e : v ≠ 0) : 0 < Flow.det2 v (offset v) := by
  have t : 0 < v.1^2+v.2^2 := by
    by_contra! h
    exact e (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg v.1,sq_nonneg v.2]))
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg v.1,sq_nonneg v.2])))
  unfold Flow.det2 offset
  dsimp only
  linarith

theorem offset_small (v : Plane) (e : SumBall.norm v < 1) : SumBall.norm (offset v) < 1 := by
  have l := abs_le.mp (le_refl |v.1|)
  have r := abs_le.mp (le_refl |v.2|)
  have a : |(offset v).1| ≤ 1/2 := by
    unfold offset;dsimp only;unfold SumBall.norm at e
    rw [abs_le]
    constructor <;> linarith [abs_nonneg v.1,abs_nonneg v.2]
  have b : |(offset v).2| ≤ 1/2 := by
    unfold offset;dsimp only;unfold SumBall.norm at e
    rw [abs_le]
    constructor <;> linarith [abs_nonneg v.1,abs_nonneg v.2]
  unfold SumBall.norm
  linarith

def direction (i : Bool) (t : I) : Diamond :=
  ⟨offset (axis i t),by have := offset_small _ (axis_inside i t);unfold SumBall.norm at this;linarith⟩

def normal (i : Bool) (s t : I) := contract s (direction i t)

theorem normal_continuous (i : Bool) : Continuous (fun z : I × I => normal i z.1 z.2) := by
  have m : Continuous (direction i) := by
    apply Continuous.subtype_mk
    have := axis_continuous i
    unfold offset;fun_prop
  exact contract_continuous.comp (continuous_fst.prodMk (m.comp continuous_snd))

theorem normal_inside (i : Bool) (s t : I) : SumBall.norm (normal i s t).val < 1 := by
  rw [normal,norm_contract]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.prop.2).trans_lt
    (offset_small _ (axis_inside i t))

theorem positive_side (i : Bool) (s t : I) (h : 0 < s) :
    0 < Flow.det2 (axis i t) (normal i s t).val := by
  have v := mul_pos (coe_pos.mpr h) (offset_pos _ (axis_nonzero i t))
  simp only [normal,contract,direction,Flow.det2] at v ⊢
  linarith

def push (i : Bool) (s t : I) := slice t (normal i s t)

theorem push_continuous (i : Bool) : Continuous (fun z : I × I => push i z.1 z.2) :=
  slice_continuous.comp (continuous_snd.prodMk (normal_continuous i))

theorem push_embedding (i : Bool) (s : I) : IsEmbedding (push i s) := by
  have t : Continuous (push i s) := (push_continuous i).comp (continuous_const.prodMk continuous_id)
  exact (t.isClosedEmbedding fun _ _ e =>
    (slice_eq.mp e).2.resolve_right (normal_inside _ _ _).ne).isEmbedding

theorem push_starts (i : Bool) (t : I) : push i 0 t = strip i (t,half) := by
  apply congrArg (slice t)
  exact Subtype.ext (by norm_num [normal,contract,segment,width,half])

theorem push_ends (s : I) (b : Bool) : push false s (bit b) = push true s (bit b) := by
  unfold push normal
  apply congrArg (slice (bit b))
  apply congrArg (contract s)
  apply Subtype.ext
  cases b <;> simp [direction,axis,bit,track_start,track_end]

theorem push_disjoint (i : Bool) {s : I} (h : 0 < s) :
    Disjoint (Set.range (push i s)) (Set.range (strip i)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ⟨⟨u,r⟩,e⟩
  obtain ⟨a,b⟩ := slice_eq.mp e.symm
  obtain rfl : t = u := b.resolve_right (normal_inside _ _ _).ne
  have j := positive_side i s t h
  rw [a] at j
  simp [segment,Flow.det2] at j
  linarith

end Jones.Arborescent.Pillow.Geometry.Ribbon
