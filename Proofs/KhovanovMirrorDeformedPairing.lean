import Proofs.KhovanovMirrorTraceEdge

/-! The integral reduced Bar–Natan differential at H = 1 is adjoint
to the differential of the mirror for the filtered trace pairing. -/

namespace Jones.Khovanov.MirrorCube

open ConcreteCube
open IntegralIdempotents (signedEdge integralSpecialization_apply)
open RationalBarNatan (integralSpecialization)
open BasepointSaddle (sum_swap sum_map_mul mul_sum_map)
open UnreducedCube (int_sum_perm)

variable {n : Nat} {w : BraidWord n}

private noncomputable def entry (s t : State w) : Int :=
  ((List.finRange w.length).map fun i => signedEdge i s t).sum

private theorem entry_action (v : State w → Int) (t : State w) :
    integralSpecialization v t = ((states w).map fun s => v s * entry s t).sum := by
  simp only [integralSpecialization_apply,entry,mul_sum_map]

private theorem entry_trace_adjoint (s t : State w) :
    ((states w).map fun m => entry s m * signedTraceMatrix m t).sum =
      ((states w).map fun m => signedTraceMatrix s m * entry (mirrorState t) (mirrorState m)).sum := by
  simp only [entry,sum_map_mul,mul_sum_map]
  rw [sum_swap (states w), sum_swap (states w), ← int_sum_perm _ (mirrorIndices_perm w)]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact signedEdge_trace_adjoint i s t

/-- Pair the integral reduced deformed cochains through the trace matrix
on each resolution, corrected by the orientation signs. -/
noncomputable def signedDeformedMirrorPair (v : State w → Int) (z : State (mirrorWord w) → Int) : Int :=
  ((states w).map fun s => ((states w).map fun t =>
    v s * signedTraceMatrix s t * z (mirrorState t)).sum).sum

/-- The signed Bar–Natan differentials on a braid and its mirror are
adjoint for the integral trace pairing. -/
theorem signedDeformedMirrorPair_differential (v : State w → Int) (z : State (mirrorWord w) → Int) :
    signedDeformedMirrorPair (integralSpecialization v) z =
      signedDeformedMirrorPair v (integralSpecialization z) := by
  have moveLeft (s t : State w) :
      ((states w).map fun m =>
        (v s * entry s m) * signedTraceMatrix m t * z (mirrorState t)).sum =
        v s * (((states w).map fun m => entry s m * signedTraceMatrix m t).sum) * z (mirrorState t) := by
    simp only [sum_map_mul,mul_sum_map,Int.mul_assoc]
  have moveRight (s t : State w) :
      ((states w).map fun m =>
        (v s * signedTraceMatrix s m) * (z (mirrorState t) * entry (mirrorState t) (mirrorState m))).sum =
        v s * (((states w).map fun m => signedTraceMatrix s m * entry (mirrorState t) (mirrorState m)).sum) *
          z (mirrorState t) := by
    simp only [sum_map_mul,mul_sum_map]
    apply congrArg List.sum
    exact List.map_congr_left (fun _ _ => by ac_rfl)
  unfold signedDeformedMirrorPair
  simp only [entry_action, sum_map_mul, mul_sum_map]
  calc
    _ = ((states w).map fun s => ((states w).map fun t => ((states w).map fun m =>
          (v s * entry s m) * signedTraceMatrix m t * z (mirrorState t)).sum).sum).sum := by
      have rearrange (m : State w) :
          ((states w).map fun t => ((states w).map fun s =>
            (v s * entry s m) * signedTraceMatrix m t * z (mirrorState t)).sum).sum =
          ((states w).map fun s => ((states w).map fun t =>
            (v s * entry s m) * signedTraceMatrix m t * z (mirrorState t)).sum).sum := sum_swap _ _ _
      rw [List.map_congr_left (fun m _ => rearrange m),sum_swap]
      apply congrArg List.sum
      exact List.map_congr_left (fun _ _ => sum_swap _ _ _)
    _ = ((states w).map fun s => ((states w).map fun t => ((states w).map fun m =>
          (v s * signedTraceMatrix s m) * (z (mirrorState t) * entry (mirrorState t) (mirrorState m))).sum).sum).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro s _
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      rw [moveLeft,moveRight,entry_trace_adjoint]
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro s _
      rw [sum_swap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro m _
      rw [← int_sum_perm _ (mirrorStates_perm w), List.map_map]
      rfl

open ChainBasis ComponentGraph ResolutionComponents
open IntegralIdempotents (tensor_factor_ne_zero circle_head_mem)
open BasepointSaddle (sum_add_map)

private theorem labelDegree_pair_bound (rs : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rs)) (ht : t ∈ labelings (closedComponents rs))
    (nonzero : IntegralIdempotents.tensor tracePair (closedComponents rs) (vertexColor s) (vertexColor t) ≠ 0) :
    labelDegree s + labelDegree t ≤ 0 := by
  let contribution (l : Labeling) (c : List Vertex) : Int :=
    if c.contains mark then 0 else labelWeight (vertexColor l (c.headD mark))
  have read (l : Labeling) (hl : l ∈ labelings (closedComponents rs)) :
      labelDegree l = ((closedComponents rs).map (contribution l)).sum := by
    conv => lhs; rw [← readColor_vertexColor rs hl]
    simp only [labelDegree,readColor,List.map_map,Function.comp_def,contribution]
  rw [read s hs, read t ht, ← sum_add_map]
  have atCircle (c : List Vertex) (hc : c ∈ closedComponents rs) :
      contribution s c + contribution t c ≤ 0 := by
    have term := tensor_factor_ne_zero rs hs ht tracePair hc (circle_head_mem hc) nonzero
    unfold contribution
    by_cases marked : c.contains mark = true
    · simp only [marked, ite_true, Int.add_zero, Int.le_refl]
    · simp only [marked]
      generalize vertexColor s (c.headD mark) = x at term ⊢
      generalize vertexColor t (c.headD mark) = y at term ⊢
      cases x <;> cases y <;> simp_all [tracePair,labelWeight] <;> decide
  have finite (ls : List (List Vertex)) (inside : ∀ c ∈ ls, c ∈ closedComponents rs) :
      (ls.map (fun c => contribution s c + contribution t c)).sum ≤ 0 := by
    induction ls with
    | nil => simp
    | cons c cs ih =>
      have first := atCircle c (inside c List.mem_cons_self)
      have rest := ih (fun d hd => inside d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons,List.sum_cons]
      omega
  exact finite (closedComponents rs) (fun _ h => h)

/-- The trace pairs only states whose total quantum degree is at most
zero in the mirrored grading. -/
theorem signedTraceMatrix_quantum (s t : State w) (nonzero : signedTraceMatrix s t ≠ 0) :
    s.bidegree.2 + (mirrorState t).bidegree.2 ≤ 0 := by
  classical
  have bits : s.bits = t.bits := Classical.byContradiction fun different =>
    nonzero (by simp [signedTraceMatrix,different])
  have trace : resolutionTrace s t ≠ 0 := fun off => nonzero (by simp [signedTraceMatrix,bits,off])
  rw [resolutionTrace_eq_tensor s t bits] at trace
  have valid : t.labels ∈ labelings (closedComponents (rows w s.bits)) := bits.symm ▸ t.valid
  have h := labelDegree_pair_bound _ s.valid valid trace
  rw [quantum_mirror]
  change quantumShift w s.height + labelDegree s.labels +
    (-quantumShift w t.height + labelDegree t.labels) ≤ 0
  rw [show t.height = s.height from (congrArg codeHeight bits).symm]
  omega

/-- Two integral cochains in strictly positive total filtration pair
to zero. -/
theorem signedDeformedMirrorPair_above {q r : Int} {v : State w → Int} {z : State (mirrorWord w) → Int}
    (highV : ∀ s, s.bidegree.2 < q → v s = 0)
    (highZ : ∀ t, t.bidegree.2 < r → z t = 0)
    (positive : 0 < q + r) :
    signedDeformedMirrorPair v z = 0 := by
  unfold signedDeformedMirrorPair
  rw [← UnreducedCube.sum_const_zero (states w)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [← UnreducedCube.sum_const_zero (states w)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases zeroPair : signedTraceMatrix s t = 0
  · rw [zeroPair, Int.mul_zero, Int.zero_mul]
  · have bound := signedTraceMatrix_quantum s t zeroPair
    have below : s.bidegree.2 < q ∨ (mirrorState t).bidegree.2 < r := by omega
    rcases below with low | low
    · rw [highV s low, Int.zero_mul, Int.zero_mul]
    · rw [highZ _ low, Int.mul_zero]

end Jones.Khovanov.MirrorCube
