import ArborescentTopology.DiagramSplice

/-!
# An embedded half-twisted band with the actual crossing arcs as its edges
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ribbon

open Topology unitInterval Patch SumBall Diagram

attribute [local irreducible] SumBall.slice Patch.rotate Ball.pt

/-- The two antipodal tracks span a line segment in each transverse slice. -/
def axis (i : Bool) (t : I) := (track i false t).val

theorem axis_continuous (i : Bool) : Continuous (axis i) := (arc_continuous i false).fst

theorem axis_nonzero (i : Bool) (t : I) : axis i t ≠ 0 := by
  intro e
  apply disjoint_arcs i t t
  refine Prod.ext ?_ rfl
  change (track i false t).val = (track i true t).val
  change (track i false t).val = 0 at e
  rw [track_other,Patch.turn]
  simp [e,neg]
  rfl

theorem axis_inside (i : Bool) (t : I) : SumBall.norm (axis i t) < 1 := by
  apply lt_of_le_of_ne (norm_bounds (track i false t)).2
  rw [ne_eq,track,rotate_rim_iff]
  norm_num [endpoint,Disk.side,SumBall.norm]

def width (r : I) : ℝ := 1-2*(r:ℝ)

theorem width_bound (r : I) : |width r| ≤ 1 :=
  abs_le.mpr ⟨by unfold width;linarith [r.prop.2],by unfold width;linarith [r.prop.1]⟩

theorem segment_inside (i : Bool) (t r : I) :
    SumBall.norm (width r • axis i t) < 1 := by
  have v : SumBall.norm (width r • axis i t) = |width r| * SumBall.norm (axis i t) := by
    simp [SumBall.norm,abs_mul]
    ring
  rw [v]
  exact (mul_le_of_le_one_left (norm_nonneg _) (width_bound _)).trans_lt (axis_inside i t)

def segment (i : Bool) (t r : I) : Diamond :=
  ⟨width r • axis i t,by have := segment_inside i t r;unfold SumBall.norm at this;linarith⟩

theorem segment_edge (i b : Bool) (t : I) : segment i t (bit b) = track i b t := by
  apply Subtype.ext
  cases b
  · simp [segment,bit,width,axis]
  rw [track_other]
  norm_num [segment,bit,width,axis,Patch.turn,neg]
  rfl

theorem segment_ends (b : Bool) (r : I) :
    segment false (bit b) r = segment true (bit b) r := by
  apply Subtype.ext
  cases b <;> simp [segment,axis,bit,track_start,track_end]

theorem segment_injective (i : Bool) (t : I) : Function.Injective (segment i t) := by
  intro r s e
  have h : width r • axis i t = width s • axis i t := congrArg Subtype.val e
  have j := smul_left_injective ℝ (axis_nonzero i t) h
  exact Subtype.ext (by unfold width at j;linarith)

def strip (i : Bool) (z : I × I) : Ball := slice z.1 (segment i z.1 z.2)

theorem strip_embedding (i : Bool) : IsEmbedding (strip i) := by
  have c : Continuous (fun z : I × I => segment i z.1 z.2) :=
    Continuous.subtype_mk ((show Continuous (fun z : I × I => width z.2) by
      unfold width;fun_prop).smul ((axis_continuous i).comp continuous_fst)) _
  have g : Continuous (strip i) := by
    unfold strip
    exact slice_continuous.comp (continuous_fst.prodMk c)
  apply (IsClosedEmbedding.isEmbedding)
  apply g.isClosedEmbedding
  rintro ⟨t,r⟩ ⟨s,u⟩ e
  obtain ⟨h,j⟩ := slice_eq.mp e
  obtain rfl : t = s := j.resolve_right (segment_inside _ _ _).ne
  exact Prod.ext rfl (segment_injective i t h)

theorem strip_edges (i : Bool) :
    crossing i = {p | ∃ b t, strip i (t,bit b) = p} := by
  ext p
  simp only [crossing,strip,segment_edge,Set.mem_ofPred_eq]

theorem strip_fixed (b : Bool) (r : I) : strip false (bit b,r) = strip true (bit b,r) :=
  congrArg (slice (bit b)) (segment_ends b r)

theorem strip_boundary (i : Bool) (t r : I) :
    (∃ p, Ball.pt 1 p = strip i (t,r)) ↔ t = 0 ∨ t = 1 := by
  rw [strip,slice_boundary]
  have e : SumBall.norm (segment i t r).val ≠ 1 := (segment_inside i t r).ne
  simp only [e,or_false]

end Jones.Arborescent.Pillow.Geometry.Ribbon
