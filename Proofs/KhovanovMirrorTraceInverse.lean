import Proofs.KhovanovMirrorDeformedPairing

/-! The inverse of the integral trace pairing is a tensor matrix on
each resolution. It reverses the filtration inequality. -/

namespace Jones.Khovanov.MirrorCube

open ConcreteCube ComponentGraph ChainBasis ResolutionComponents
open IntegralIdempotents (tensor weightedTensor weightedTensor_inverse circle_head_mem)
open BarNatanConjugation (fiber mem_fiber)
open UnreducedCube (sum_const_zero)

variable {n : Nat} {w : BraidWord n}

private def traceBlock (c : List Vertex) (x y : Bool) : Int :=
  if c.contains mark then 1 else tracePair x y

private def inverseBlock (c : List Vertex) (x y : Bool) : Int :=
  if c.contains mark then 1 else inverseTracePair x y

private theorem trace_weighted (s t : State w) (same : s.bits = t.bits) :
    resolutionTrace s t = weightedTensor traceBlock (closedComponents (rows w s.bits)) s.color t.color := by
  let rs := rows w s.bits
  have tValid : t.labels ∈ labelings (closedComponents rs) := by
    change t.labels ∈ labelings (closedComponents (rows w s.bits))
    rw [same]
    exact t.valid
  rw [resolutionTrace_eq_tensor s t same]
  unfold tensor weightedTensor
  apply congrArg List.prod
  apply List.map_congr_left
  intro c hc
  by_cases hm : c.contains mark = true
  · have head := circle_head_mem hc
    have includes := List.contains_iff_mem.mp hm
    have sMark := (BarNatanEdgeTensor.vertexColor_constantOn rs s.valid c hc _ head mark includes).trans
      (vertexColor_mark rs s.valid)
    have tMark := (BarNatanEdgeTensor.vertexColor_constantOn rs tValid c hc _ head mark includes).trans
      (vertexColor_mark rs tValid)
    change tracePair (vertexColor s.labels (c.headD mark)) (vertexColor t.labels (c.headD mark)) = _
    rw [sMark,tMark]
    exact (ite_eq_left hm).symm
  · exact (ite_eq_right hm).symm

/-- The inverse trace matrix preserves the resolution and fixes the
marked line. Its unmarked circle matrix is the inverse Frobenius form. -/
noncomputable def signedInverseTraceMatrix (s t : State w) : Int := by
  classical
  exact if s.bits = t.bits then orientationGauge s.bits *
    weightedTensor inverseBlock (closedComponents (rows w s.bits)) s.color t.color else 0

theorem signedTraceMatrix_symm (s t : State w) : signedTraceMatrix s t = signedTraceMatrix t s := by
  classical
  by_cases bits : s.bits = t.bits
  · rw [signedTraceMatrix, signedTraceMatrix, ite_eq_left bits, ite_eq_left bits.symm, bits]
    have same : resolutionTrace s t = resolutionTrace t s := by
      simp only [resolutionTrace,Bool.or_comm (s.color _) (t.color _)]
    rw [same]
  · simp [signedTraceMatrix,bits,Ne.symm bits]

theorem signedInverseTraceMatrix_symm (s t : State w) : signedInverseTraceMatrix s t = signedInverseTraceMatrix t s := by
  classical
  by_cases bits : s.bits = t.bits
  · rw [signedInverseTraceMatrix,signedInverseTraceMatrix,ite_eq_left bits,ite_eq_left bits.symm,bits]
    have localSymm (c : List Vertex) (x y : Bool) : inverseBlock c x y = inverseBlock c y x := by
      simp only [inverseBlock,inverseTracePair,Bool.and_comm x y,Bool.or_comm x y]
    simp only [weightedTensor,localSymm _ (s.color _)]
  · simp [signedInverseTraceMatrix,bits,Ne.symm bits]

/-- Multiplying the trace matrix by its inverse gives the identity
on the finite reduced state basis. -/
theorem signedTraceMatrix_inverse (s t : State w) :
    ((states w).map fun m => signedTraceMatrix s m * signedInverseTraceMatrix m t).sum =
      if s = t then 1 else 0 := by
  classical
  rw [IntegralIdempotents.sum_states_supported t.bits
    (fun m => signedTraceMatrix s m * signedInverseTraceMatrix m t)
    (fun m different => by simp [signedInverseTraceMatrix,different])]
  by_cases bits : s.bits = t.bits
  · let rs := rows w s.bits
    have tValid : t.labels ∈ labelings (closedComponents rs) := by
      change t.labels ∈ labelings (closedComponents (rows w s.bits))
      rw [bits]
      exact t.valid
    have labels : (s.labels = t.labels) ↔ s = t := by
      exact ⟨fun h => State.ext_by_bits_color bits (congrArg vertexColor h), congrArg State.labels⟩
    have atM (m : State w) (mem : m ∈ fiber w t.bits) :
        signedTraceMatrix s m * signedInverseTraceMatrix m t =
          weightedTensor traceBlock (closedComponents rs) s.color m.color *
            weightedTensor inverseBlock (closedComponents rs) m.color t.color := by
      have mt := mem_fiber.mp mem
      have sm := bits.trans mt.symm
      rw [signedTraceMatrix, signedInverseTraceMatrix, ite_eq_left sm, ite_eq_left mt, trace_weighted s m sm]
      change (orientationGauge s.bits * _) * (orientationGauge m.bits * _) = _
      rw [← sm]
      calc
        _ = (orientationGauge s.bits * orientationGauge s.bits) *
            (weightedTensor traceBlock (closedComponents rs) s.color m.color *
              weightedTensor inverseBlock (closedComponents rs) m.color t.color) := by ac_rfl
        _ = _ := by rw [orientationGauge_unit,Int.one_mul]
    rw [List.map_congr_left atM]
    have fiberRead : ((fiber w t.bits).map fun m =>
        weightedTensor traceBlock (closedComponents rs) s.color m.color *
          weightedTensor inverseBlock (closedComponents rs) m.color t.color).sum =
      ((labelings (closedComponents rs)).map fun l =>
        weightedTensor traceBlock (closedComponents rs) (vertexColor s.labels) (vertexColor l) *
          weightedTensor inverseBlock (closedComponents rs) (vertexColor l) (vertexColor t.labels)).sum := by
      unfold fiber
      simp only [List.map_map,Function.comp_def,State.color]
      rw [List.attach_map_val (f := fun l =>
        weightedTensor traceBlock (closedComponents rs) (vertexColor s.labels) (vertexColor l) *
          weightedTensor inverseBlock (closedComponents rs) (vertexColor l) (vertexColor t.labels))]
      rw [← bits]
    rw [fiberRead]
    have inverse := weightedTensor_inverse rs s.valid tValid traceBlock inverseBlock
      (fun c hm x y => by
        simpa only [traceBlock,inverseBlock,hm,Bool.false_eq_true,ite_false] using tracePair_inverse x y)
      (fun c hm => by simp only [traceBlock,inverseBlock,hm,ite_true,Int.one_mul])
    refine inverse.trans ?_
    by_cases same : s = t
    · rw [ite_eq_left (labels.mpr same), ite_eq_left same]
    · rw [ite_eq_right (fun h => same (labels.mp h)), ite_eq_right same]
  · have none : s ≠ t := fun eq => bits (congrArg State.bits eq)
    have off (m : State w) (mem : m ∈ fiber w t.bits) :
        signedTraceMatrix s m * signedInverseTraceMatrix m t = 0 := by
      have sm : s.bits ≠ m.bits := fun hm => bits (hm.trans (mem_fiber.mp mem))
      simp [signedTraceMatrix,sm]
    rw [List.map_congr_left off,sum_const_zero,ite_eq_right none]

theorem signedInverseTraceMatrix_inverse (s t : State w) :
    ((states w).map fun m => signedInverseTraceMatrix s m * signedTraceMatrix m t).sum =
      if s = t then 1 else 0 := by
  have same (m : State w) :
      signedInverseTraceMatrix s m * signedTraceMatrix m t =
        signedTraceMatrix t m * signedInverseTraceMatrix m s := by
    rw [signedInverseTraceMatrix_symm s m,signedTraceMatrix_symm m t,Int.mul_comm]
  rw [List.map_congr_left (fun m _ => same m), signedTraceMatrix_inverse]
  by_cases eq : s = t <;> simp [eq,eq_comm]

private theorem factor_of_nonzero_prod {α : Type} (ls : List α) (f : α → Int)
    (nonzero : (ls.map f).prod ≠ 0) {c : α} (member : c ∈ ls) : f c ≠ 0 := by
  induction ls with
  | nil => simp at member
  | cons x ls ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · intro zero
      exact nonzero (by simp [zero])
    · exact ih (fun zero => nonzero (by simp [zero])) inTail

private theorem labelDegree_inverse_bound (rs : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rs)) (ht : t ∈ labelings (closedComponents rs))
    (nonzero : weightedTensor inverseBlock (closedComponents rs) (vertexColor s) (vertexColor t) ≠ 0) :
    0 ≤ labelDegree s + labelDegree t := by
  let weight (l : Labeling) (c : List Vertex) : Int :=
    if c.contains mark then 0 else labelWeight (vertexColor l (c.headD mark))
  have read (l : Labeling) (valid : l ∈ labelings (closedComponents rs)) :
      labelDegree l = ((closedComponents rs).map (weight l)).sum := by
    conv => lhs; rw [← readColor_vertexColor rs valid]
    simp only [labelDegree,readColor,List.map_map,Function.comp_def,weight]
  rw [read s hs, read t ht, ← BasepointSaddle.sum_add_map]
  have atCircle (c : List Vertex) (hc : c ∈ closedComponents rs) : 0 ≤ weight s c + weight t c := by
    have term := factor_of_nonzero_prod (closedComponents rs)
      (fun d => inverseBlock d (vertexColor s (d.headD mark)) (vertexColor t (d.headD mark))) nonzero hc
    unfold weight
    by_cases marked : c.contains mark = true
    · simp only [marked, ite_true, Int.add_zero, Int.le_refl]
    · simp only [marked]
      generalize vertexColor s (c.headD mark) = x at term ⊢
      generalize vertexColor t (c.headD mark) = y at term ⊢
      cases x <;> cases y <;> simp_all [inverseBlock,inverseTracePair,labelWeight] <;> decide
  have finite (ls : List (List Vertex)) (inside : ∀ c ∈ ls, c ∈ closedComponents rs) :
      0 ≤ (ls.map (fun c => weight s c + weight t c)).sum := by
    induction ls with
    | nil => simp
    | cons c cs ih =>
      have first := atCircle c (inside c List.mem_cons_self)
      have rest := ih (fun d hd => inside d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons,List.sum_cons]
      omega
  exact finite (closedComponents rs) (fun _ h => h)

/-- The inverse trace matrix pairs only states with nonnegative
total quantum degree in the mirrored grading. -/
theorem signedInverseTraceMatrix_quantum (s t : State w) (nonzero : signedInverseTraceMatrix s t ≠ 0) :
    0 ≤ s.bidegree.2 + (mirrorState t).bidegree.2 := by
  classical
  have bits : s.bits = t.bits := Classical.byContradiction fun different =>
    nonzero (by simp [signedInverseTraceMatrix,different])
  have trace : weightedTensor inverseBlock (closedComponents (rows w s.bits)) s.color t.color ≠ 0 :=
    fun off => nonzero (by simp only [signedInverseTraceMatrix,ite_eq_left bits,off,Int.mul_zero])
  have valid : t.labels ∈ labelings (closedComponents (rows w s.bits)) := bits.symm ▸ t.valid
  have bound := labelDegree_inverse_bound _ s.valid valid trace
  rw [quantum_mirror]
  change 0 ≤ quantumShift w s.height + labelDegree s.labels +
    (-quantumShift w t.height + labelDegree t.labels)
  rw [show t.height = s.height from (congrArg codeHeight bits).symm]
  omega

open BasepointSaddle (sum_swap sum_map_mul mul_sum_map)

private theorem sum_state_delta (s : State w) (a : State w → Int) :
    ((states w).map fun t => (if s = t then 1 else 0) * a t).sum = a s := by
  classical
  rw [← UnreducedCube.sum_delta_int (states w) (states_nodup w) s (mem_states s) a]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases same : t = s
  · subst t
    simp
  · simp [same,Ne.symm same]

/-- The trace map evaluates a mirror cochain as a coordinate
functional on the primal cube. -/
noncomputable def traceRead (z : State (mirrorWord w) → Int) (s : State w) : Int :=
  ((states w).map fun t => signedTraceMatrix s t * z (mirrorState t)).sum

/-- Convert a coordinate functional to a mirror cochain by applying the
inverse trace form. -/
noncomputable def signedTraceDual (a : State w → Int) (t : State (mirrorWord w)) : Int :=
  ((states w).map fun s => signedInverseTraceMatrix (unmirrorState t) s * a s).sum

theorem traceRead_signedTraceDual (a : State w → Int) : traceRead (signedTraceDual a) = a := by
  funext s
  unfold traceRead signedTraceDual
  simp only [unmirror_mirrorState, mul_sum_map, ← Int.mul_assoc]
  rw [sum_swap (states w)]
  have contract (t : State w) :
      ((states w).map fun u => signedTraceMatrix s u * signedInverseTraceMatrix u t * a t).sum =
        (if s = t then 1 else 0) * a t := by
    rw [← sum_map_mul, signedTraceMatrix_inverse]
  rw [List.map_congr_left (fun t _ => contract t),sum_state_delta]

theorem signedTraceDual_traceRead (z : State (mirrorWord w) → Int) : signedTraceDual (traceRead z) = z := by
  funext s
  unfold signedTraceDual traceRead
  simp only [mul_sum_map, ← Int.mul_assoc]
  rw [sum_swap (states w)]
  have contract (t : State w) :
      ((states w).map fun u =>
        signedInverseTraceMatrix (unmirrorState s) u * signedTraceMatrix u t * z (mirrorState t)).sum =
        (if unmirrorState s = t then 1 else 0) * z (mirrorState t) := by
    rw [← sum_map_mul,signedInverseTraceMatrix_inverse]
  rw [List.map_congr_left (fun t _ => contract t),sum_state_delta,mirror_unmirrorState]

theorem signedDeformedMirrorPair_traceRead (v : State w → Int) (z : State (mirrorWord w) → Int) :
    signedDeformedMirrorPair v z = ((states w).map fun s => v s * traceRead z s).sum := by
  simp only [signedDeformedMirrorPair,traceRead,mul_sum_map,Int.mul_assoc]

theorem signedDeformedMirrorPair_signedTraceDual (v a : State w → Int) :
    signedDeformedMirrorPair v (signedTraceDual a) = ((states w).map fun s => v s * a s).sum := by
  rw [signedDeformedMirrorPair_traceRead,traceRead_signedTraceDual]

/-- A functional supported in quantum degrees at most q corresponds
to a mirror cochain of filtration at least minus q. -/
theorem signedTraceDual_filtration {q : Int} {a : State w → Int}
    (supported : ∀ s, q < s.bidegree.2 → a s = 0) :
    ∀ t, t.bidegree.2 < -q → signedTraceDual a t = 0 := by
  intro t below
  unfold signedTraceDual
  rw [← sum_const_zero (states w)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  by_cases off : signedInverseTraceMatrix (unmirrorState t) s = 0
  · rw [off,Int.zero_mul]
  · have swapped : signedInverseTraceMatrix s (unmirrorState t) ≠ 0 :=
      fun h => off ((signedInverseTraceMatrix_symm _ _).trans h)
    have bound := signedInverseTraceMatrix_quantum _ _ swapped
    rw [mirror_unmirrorState] at bound
    rw [supported s (by omega),Int.mul_zero]

end Jones.Khovanov.MirrorCube
