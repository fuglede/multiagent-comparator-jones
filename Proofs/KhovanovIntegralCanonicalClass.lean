import Proofs.KhovanovIntegralMixedSaddles
import Proofs.KhovanovRationalBarNatanFreeRank

namespace Jones.Khovanov.IntegralIdempotents

open ConcreteCube ChainBasis ResolutionComponents SmoothingOrientation
open BarNatanColoring (canonical canonical_color canonicalColor)
open BarNatanConjugation (fiber mem_fiber)
open BasepointSaddle (sum_add_map sum_swap mul_sum_map sum_map_mul)
open BraidCubeDifferential (leftSource rightSource)
open RationalBarNatan (integralSpecialization)
open UnreducedCube (sum_const_zero sum_delta_int)

variable {n : Nat} {word : BraidWord n}

private theorem sum_flatMap {α β : Type} (ls : List α) (f : α → List β) (g : β → Int) :
    ((ls.flatMap f).map g).sum = (ls.map (fun x => ((f x).map g).sum)).sum := by
  induction ls with
  | nil => rfl
  | cons x ls ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem signedDifferential_apply (v : State word → Int) (t : State word) :
    ReducedScalars.signedDifferential v t =
      ((states word).map fun s => v s * UnreducedCube.signedCoefficient (s,true) (t,true)).sum := by
  change (((states word).flatMap fun s => [(s,false),(s,true)]).map fun q =>
    ReducedScalars.includeVector v q * UnreducedCube.signedCoefficient q (t,true)).sum = _
  rw [sum_flatMap]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ReducedScalars.includeVector,
    Bool.false_eq_true, ite_false, ite_true, Int.zero_mul, Int.zero_add, Int.add_zero]

theorem integralSpecialization_apply (v : State word → Int) (t : State word) :
    integralSpecialization v t = ((states word).map fun s =>
      ((List.finRange word.length).map fun i => v s * signedEdge i s t).sum).sum := by
  unfold integralSpecialization UnreducedCube.signedReducedCorrection
  rw [signedDifferential_apply, ← sum_add_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [← Int.mul_add]
  unfold UnreducedCube.signedCoefficient UnreducedCube.signedReducedCorrectionEntry
  rw [← sum_add_map, mul_sum_map]
  simp only [signedEdge_eq_integral]

private theorem sum_states_supported (bits : Fin word.length → Bool) (f : State word → Int)
    (off : ∀ t, t.bits ≠ bits → f t = 0) :
    ((states word).map f).sum = ((fiber word bits).map f).sum := by
  letI : DecidableEq (Fin word.length → Bool) := fun _ _ => Classical.propDecidable _
  change (((BraidCubeStates.bitVectors word.length).flatMap (fiber word)).map f).sum = _
  rw [sum_flatMap, ← sum_delta_int (BraidCubeStates.bitVectors word.length) (BraidCubeStates.bitVectors_nodup _)
    bits (BraidCubeStates.mem_bitVectors _ _) (fun b => ((fiber word b).map f).sum)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  by_cases same : b = bits
  · simp [same]
  · have other : (b == bits) = false := Bool.eq_false_iff.mpr fun h => same (beq_iff_eq.mp h)
    rw [other]
    change ((fiber word b).map f).sum = 0
    rw [List.map_congr_left (fun s hs => off s (fun h => same ((mem_fiber.mp hs).symm.trans h))), sum_const_zero]

/-- The monomial expansion of the canonical reduced idempotent. -/
noncomputable def canonicalVector (word : BraidWord n) (t : State word) : Int := by
  classical
  exact if t.bits = (canonical word).bits then
    tensor toMonomial (closedComponents (rows word t.bits)) (canonical word).color t.color
  else 0

/-- The canonical idempotent coordinate, acting on a single monomial state. -/
noncomputable def canonicalWeight (word : BraidWord n) (t : State word) : Int := by
  classical
  exact if t.bits = (canonical word).bits then
    tensor fromMonomial (closedComponents (rows word t.bits)) t.color (canonical word).color
  else 0

theorem canonicalVector_off {t : State word} (off : t.bits ≠ (canonical word).bits) : canonicalVector word t = 0 :=
  ite_eq_right off

theorem canonicalWeight_off {t : State word} (off : t.bits ≠ (canonical word).bits) : canonicalWeight word t = 0 :=
  ite_eq_right off

theorem canonicalVector_parity_at {t : State word} (same : t.bits = (canonical word).bits) :
    UnreducedCube.parity (canonicalVector word t) =
      BarNatanBasisChange.coefficient (canonical word).labels t.labels := by
  rw [canonicalVector, ite_eq_left same]
  exact tensor_toMonomial_parity (rows word t.bits) (same.symm ▸ (canonical word).valid) t.valid

theorem canonicalWeight_parity_at {t : State word} (same : t.bits = (canonical word).bits) :
    UnreducedCube.parity (canonicalWeight word t) =
      BarNatanBasisChange.coefficient t.labels (canonical word).labels := by
  rw [canonicalWeight, ite_eq_left same]
  exact tensor_fromMonomial_parity (rows word t.bits) t.valid (same.symm ▸ (canonical word).valid)

/-- Reduction modulo two takes the signed integral canonical cycle
to the existing characteristic-two canonical vector. -/
theorem canonicalVector_modTwo (word : BraidWord n) :
    ReducedScalars.modTwo (canonicalVector word) = BarNatanBasisChange.changeCube (Pivot.basis (canonical word)) := by
  funext t
  by_cases same : t.bits = (canonical word).bits
  · exact (canonicalVector_parity_at same).trans (BarNatanConjugation.changeCube_basis_at same.symm).symm
  · change UnreducedCube.parity (canonicalVector word t) = _
    rw [canonicalVector_off same, BarNatanConjugation.changeCube_eq_transform, BarNatanConjugation.transform]
    change false = _
    symm
    rw [← Linearization.sum_false (fiber word t.bits)]
    apply Linearization.sum_congr
    intro s hs
    have off : s ≠ canonical word := fun eq => same ((mem_fiber.mp hs).symm.trans (congrArg State.bits eq))
    simp [Pivot.basis, Ne.symm off]

private theorem canonical_mixed (word : BraidWord n) (i : Fin word.length) :
    (canonical word).color (leftSource word i) ≠ (canonical word).color (rightSource word i) := by
  have len : (rows word (canonical word).bits).length = word.length := by simp [rows]
  have left := len ▸ leftSource_mem word (canonical word).bits i
  have right := len ▸ rightSource_mem word (canonical word).bits i
  simp only [canonical_color, canonicalColor, ite_eq_left left, ite_eq_left right]
  rw [show (leftSource word i).2 = word[i.val].index.val from source_column _ _,
    show (rightSource word i).2 = word[i.val].index.val + 1 from source_column _ _]
  change (!decide (word[i.val].index.val % 2 = 1)) ≠ (!decide ((word[i.val].index.val + 1) % 2 = 1))
  intro same
  by_cases a : word[i.val].index.val % 2 = 1 <;>
    by_cases b : (word[i.val].index.val + 1) % 2 = 1 <;> simp [a,b] at same <;> omega

/-- The integral canonical vector is closed under the signed
reduced Bar–Natan differential at H = 1. -/
theorem integralSpecialization_canonicalVector (word : BraidWord n) :
    integralSpecialization (canonicalVector word) = fun _ => 0 := by
  funext t
  rw [integralSpecialization_apply, sum_swap]
  have off (i : Fin word.length) :
      ((states word).map fun s => canonicalVector word s * signedEdge i s t).sum = 0 := by
    rw [sum_states_supported (canonical word).bits _ (fun s h => by rw [canonicalVector_off h, Int.zero_mul])]
    by_cases edge : (canonical word).bits i = false ∧ t.bits = raise (canonical word).bits i
    · unfold fiber
      simp only [List.map_map, Function.comp_def, canonicalVector, ite_true]
      exact signed_output_of_mixed i (canonical word) t edge.1 edge.2 (canonical_mixed word i)
    · have offFiber (s : State word) (hs : s ∈ fiber word (canonical word).bits) :
          canonicalVector word s * signedEdge i s t = 0 := by
        rw [signedEdge_off i s t (by rwa [mem_fiber.mp hs]), Int.mul_zero]
      rw [List.map_congr_left offFiber, sum_const_zero]
  simp only [off, sum_const_zero]

noncomputable def canonicalCoordinate (word : BraidWord n) (v : State word → Int) : Int :=
  ((states word).map fun t => v t * canonicalWeight word t).sum

/-- Reduction modulo two also commutes with the canonical cocycle. -/
theorem canonicalCoordinate_modTwo (word : BraidWord n) (v : State word → Int) :
    UnreducedCube.parity (canonicalCoordinate word v) =
      BarNatanBasisChange.changeCube (ReducedScalars.modTwo v) (canonical word) := by
  classical
  rw [canonicalCoordinate, UnreducedCube.parity_sum, BarNatanConjugation.changeCube_eq_transform,
    BarNatanConjugation.transform, ← BarNatanConjugation.sum_states_at]
  apply Linearization.sum_congr
  intro t _
  rw [UnreducedCube.parity_mul]
  by_cases same : t.bits = (canonical word).bits
  · simp [same, canonicalWeight_parity_at same, ReducedScalars.modTwo]
  · rw [canonicalWeight_off same]
    change (UnreducedCube.parity (v t) && false) = _
    simp [same]

/-- The canonical idempotent coordinate vanishes on all signed boundaries. -/
theorem canonicalCoordinate_integralSpecialization (word : BraidWord n) (v : State word → Int) :
    canonicalCoordinate word (integralSpecialization v) = 0 := by
  unfold canonicalCoordinate
  simp only [integralSpecialization_apply, sum_map_mul]
  rw [sum_swap]
  have off (s : State word) :
      ((states word).map fun t => ((List.finRange word.length).map fun i =>
        v s * signedEdge i s t * canonicalWeight word t).sum).sum = 0 := by
    rw [sum_swap]
    have byEdge (i : Fin word.length) :
        ((states word).map fun t => v s * signedEdge i s t * canonicalWeight word t).sum = 0 := by
      rw [sum_states_supported (canonical word).bits _ (fun t h => by rw [canonicalWeight_off h, Int.mul_zero])]
      simp only [Int.mul_assoc, ← mul_sum_map]
      rw [show ((fiber word (canonical word).bits).map fun t => signedEdge i s t * canonicalWeight word t).sum = 0 from ?_,
        Int.mul_zero]
      by_cases edge : s.bits i = false ∧ (canonical word).bits = raise s.bits i
      · unfold fiber
        simp only [List.map_map, Function.comp_def, canonicalWeight, ite_true]
        rw [List.map_congr_left (fun _ _ => Int.mul_comm _ _)]
        exact signed_input_to_mixed i s (canonical word) edge.1 edge.2 (canonical_mixed word i)
      · have offFiber (t : State word) (ht : t ∈ fiber word (canonical word).bits) :
            signedEdge i s t * canonicalWeight word t = 0 := by
          rw [signedEdge_off i s t (by rwa [mem_fiber.mp ht]), Int.zero_mul]
        rw [List.map_congr_left offFiber, sum_const_zero]
    simp only [byEdge, sum_const_zero]
  simp only [off, sum_const_zero]

/-- The integral canonical cycle pairs to one with the canonical cocycle. -/
theorem canonicalCoordinate_canonicalVector (word : BraidWord n) :
    canonicalCoordinate word (canonicalVector word) = 1 := by
  unfold canonicalCoordinate
  rw [sum_states_supported (canonical word).bits _ (fun t h => by rw [canonicalVector_off h, Int.zero_mul])]
  unfold fiber
  simp only [List.map_map, Function.comp_def, canonicalVector, canonicalWeight, ite_true]
  let cs := closedComponents (rows word (canonical word).bits)
  let f (l : Labeling) := tensor toMonomial cs (canonical word).color (vertexColor l) *
    tensor fromMonomial cs (vertexColor l) (canonical word).color
  change ((labelings cs).attach.map (fun x => f x.val)).sum = 1
  rw [List.attach_map_val (f := f) (l := labelings cs)]
  simpa only [f, cs, State.color, ite_eq_left rfl, ite_true] using
    tensor_to_from (rows word (canonical word).bits) (canonical word).valid (canonical word).valid

end Jones.Khovanov.IntegralIdempotents
