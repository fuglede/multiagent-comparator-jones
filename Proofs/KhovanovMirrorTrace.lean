import Proofs.KhovanovMirrorSigns
import Proofs.KhovanovUnreducedSaddle

/-! The Frobenius pairing for the signed deformation at H = 1.
The trace is zero on 1, and one on X and on X squared. -/

namespace Jones.Khovanov.MirrorCube

open ConcreteCube ComponentGraph ChainBasis ResolutionComponents
open BraidSaddleConnectivity SmoothingOrientation BraidFaceQuotient
open BraidCubeDifferential (leftSource rightSource)
open BarNatanConcreteSaddles (splitAt splitAt_iff)
open IntegralIdempotents (merge split tensor)
open BasepointSaddle (circleLabels twoCircleLabels)

def tracePair (x y : Bool) : Int := if x || y then 1 else 0

def inverseTracePair (x y : Bool) : Int :=
  if x && y then 0 else if x || y then 1 else -1

theorem tracePair_symm (x y : Bool) : tracePair x y = tracePair y x := by
  simp [tracePair, Bool.or_comm]

theorem tracePair_inverse (x z : Bool) :
    tracePair x false * inverseTracePair false z + tracePair x true * inverseTracePair true z =
      if x = z then 1 else 0 := by
  cases x <;> cases z <;> decide

def markedChoices (isMarked : Bool) : List Bool :=
  if isMarked then [true] else circleLabels

def fineChoices (aMarked bMarked : Bool) : List (Bool × Bool) :=
  twoCircleLabels.filter fun p => (!aMarked || p.1) && (!bMarked || p.2)

/-- The signed merge and split are adjoint for the trace pairing.
When a fine component is marked, all label sums on that component
and its coarse parent are restricted to X. -/
theorem trace_merge_split (ma mb a b c : Bool)
    (separate : (ma && mb) = false) (ha : ma = true → a = true) (hb : mb = true → b = true)
    (hc : (ma || mb) = true → c = true) :
    ((markedChoices (ma || mb)).map fun pc => merge a b pc * tracePair pc c).sum =
      ((fineChoices ma mb).map fun p => tracePair a p.1 * tracePair b p.2 * split c p.1 p.2).sum := by
  cases ma <;> cases mb <;> cases a <;> cases b <;> cases c <;>
    simp_all <;> decide

variable {n : Nat} {w : BraidWord n}

theorem tensor_trace_eq_indicator (rs : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rs)) (ht : t ∈ labelings (closedComponents rs)) :
    tensor tracePair (closedComponents rs) (vertexColor s) (vertexColor t) =
      if ((closedVertices n rs.length).all (fun x => vertexColor s x || vertexColor t x)) then 1 else 0 := by
  have product (cs : Components) :
      tensor tracePair cs (vertexColor s) (vertexColor t) =
        if cs.all (fun c => vertexColor s (c.headD mark) || vertexColor t (c.headD mark)) then 1 else 0 := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      change tracePair (vertexColor s (c.headD mark)) (vertexColor t (c.headD mark)) *
          tensor tracePair cs (vertexColor s) (vertexColor t) = _
      rw [ih, List.all_cons]
      cases h : (vertexColor s (c.headD mark) || vertexColor t (c.headD mark)) <;>
        simp only [tracePair, h, Bool.false_and, Bool.true_and, ite_true, Bool.false_eq_true, ite_false, Int.one_mul, Int.zero_mul]
  rw [product]
  have compatible :
      (closedComponents rs).all (fun c => vertexColor s (c.headD mark) || vertexColor t (c.headD mark)) =
        (closedVertices n rs.length).all (fun x => vertexColor s x || vertexColor t x) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · intro test x hx
      obtain ⟨c,hc,member,_⟩ := closedComponents_unique_block rs hx
      have head := IntegralIdempotents.circle_head_mem hc
      rw [BarNatanEdgeTensor.vertexColor_constantOn rs hs c hc _ member _ head,
        BarNatanEdgeTensor.vertexColor_constantOn rs ht c hc _ member _ head]
      exact test c hc
    · intro test c hc
      have grid := (closedComponents_flatten_perm rs).mem_iff.mp
        (List.mem_flatten.mpr ⟨c,hc,IntegralIdempotents.circle_head_mem hc⟩)
      exact test _ grid
  rw [compatible]

/-- Identify cochains in the same resolution by the tensor trace matrix. -/
def resolutionTrace (s t : State w) : Int :=
  if ((closedVertices n w.length).all fun x => s.color x || t.color x) then 1 else 0

theorem resolutionTrace_eq_tensor (s t : State w) (same : s.bits = t.bits) :
    resolutionTrace s t = tensor tracePair (closedComponents (rows w s.bits)) s.color t.color := by
  have valid : t.labels ∈ labelings (closedComponents (rows w s.bits)) := same.symm ▸ t.valid
  change resolutionTrace s t = tensor tracePair (closedComponents (rows w s.bits)) (vertexColor s.labels) (vertexColor t.labels)
  rw [tensor_trace_eq_indicator _ s.valid valid]
  have len : (rows w s.bits).length = w.length := by
    simp only [rows, List.length_map, orientedRows_length]
  rw [len]
  rfl

end Jones.Khovanov.MirrorCube
