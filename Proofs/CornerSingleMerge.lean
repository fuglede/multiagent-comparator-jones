import Proofs.CornerLoopIndependence

/-! The two types of states contributing immediately inside a raw endpoint. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube ResolutionComponents
open scoped Classical

/-- The gap below the maximum circle count is twice the number of
merges in any sequence of distinct chosen toggles. -/
theorem switchedFrom_deficit_even (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) :
    ∃ merges : Nat, componentCount (rows b.word (switchedCodeFrom initial chosen)) + 2 * merges =
      componentCount (rows b.word initial) + chosen.length := by
  induction chosen with
  | nil => exact ⟨0, by simp⟩
  | cons i rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨merges, count⟩ := ih tail
    rw [switchedFrom_cons initial rest i fresh, List.length_cons]
    rcases toggle_count_cases b.word (switchedCodeFrom initial rest) i with merge | split
    · exact ⟨merges + 1, by omega⟩
    · exact ⟨merges, by omega⟩

/-- At any starting smoothing, one merge is witnessed by a singleton
whose saddle tails lie on different circles or by an incompatible pair
of individually splitting switches. -/
def MergeWitnessFrom (b : Braid) (initial : Fin b.word.length → Bool) : List (Fin b.word.length) → Prop
  | [i] => ¬ LoopAt b initial i
  | [i,j] => LoopAt b initial i ∧ LoopAt b initial j ∧ i ≠ j ∧
      ¬ LoopAt b (switchedCodeFrom initial [i]) j
  | _ => False

theorem mergeWitnessFrom_count {b : Braid} {initial : Fin b.word.length → Bool}
    {witness : List (Fin b.word.length)} (h : MergeWitnessFrom b initial witness) :
    componentCount (rows b.word (switchedCodeFrom initial witness)) + 2 =
      componentCount (rows b.word initial) + witness.length := by
  match witness with
  | [i] =>
    rw [switchedFrom_cons initial [] i (by simp), switchedFrom_nil]
    rcases toggle_count_cases b.word initial i with merge | split
    · simp only [List.length_cons, List.length_nil]
      omega
    · exact (h ((toggle_splits_iff b.word initial i).mp split)).elim
  | [i,j] =>
    obtain ⟨loopI,_,different,incompatible⟩ := h
    have first := (toggle_splits_iff b.word initial i).mpr loopI
    rw [switchedFrom_of_perm _ (List.Perm.swap j i []), switchedFrom_cons _ [i] j (by simp [different.symm])]
    have singleton : switchedCodeFrom initial [i] = toggle initial i := by
      rw [switchedFrom_cons initial [] i (by simp), switchedFrom_nil]
    rcases toggle_count_cases b.word (switchedCodeFrom initial [i]) j with merge | split
    · rw [singleton] at merge ⊢
      simp only [List.length_cons, List.length_nil]
      omega
    · exact (incompatible ((toggle_splits_iff b.word (switchedCodeFrom initial [i]) j).mp split)).elim
  | [] | _ :: _ :: _ :: _ => exact False.elim h

theorem mergeWitnessFrom_length_le_two {b : Braid} {initial : Fin b.word.length → Bool}
    {witness : List (Fin b.word.length)} (h : MergeWitnessFrom b initial witness) : witness.length ≤ 2 := by
  match witness with
  | [i] | [i,j] => simp
  | [] | _ :: _ :: _ :: _ => exact False.elim h

theorem mergeWitnessFrom_of_not_independent {b : Braid} {initial : Fin b.word.length → Bool} {chosen : List (Fin b.word.length)}
    (nonindependent : ¬ IndependentSwitchesFrom b initial chosen) :
    ∃ witness rest, chosen.Perm (rest ++ witness) ∧ MergeWitnessFrom b initial witness := by
  by_cases loops : ∀ i ∈ chosen, LoopAt b initial i
  · have pair : ∃ i ∈ chosen, ∃ j ∈ chosen, MergeWitnessFrom b initial [i,j] := by
      apply Classical.byContradiction
      intro absent
      apply nonindependent
      refine ⟨loops, fun i hi j hj ne => ?_⟩
      apply Classical.byContradiction
      intro incompatible
      exact absent ⟨i,hi,j,hj,loops i hi,loops j hj,ne,incompatible⟩
    obtain ⟨i,hi,j,hj,conflict⟩ := pair
    have jRemains := (List.mem_erase_of_ne conflict.2.2.1.symm).mpr hj
    let rest := (chosen.erase i).erase j
    have perm : chosen.Perm ([i,j] ++ rest) :=
      (List.perm_cons_erase hi).trans ((List.perm_cons_erase jRemains).cons i)
    exact ⟨[i,j],rest,perm.trans List.perm_append_comm,conflict⟩
  · simp only [Classical.not_forall] at loops
    obtain ⟨i,hi,nonloop⟩ := loops
    have perm : chosen.Perm ([i] ++ chosen.erase i) := List.perm_cons_erase hi
    exact ⟨[i],chosen.erase i,perm.trans List.perm_append_comm,nonloop⟩

/-- A minimal obstruction to an all-split selection is either a
nonloop crossing or a pair of incompatible loop crossings. -/
def CornerMergeWitness (b : Braid) (base : Bool) : List (Fin b.word.length) → Prop
  | [i] => ¬CornerLoop b base i
  | [i,j] => CornerLoopConflict b base i j
  | _ => False

private theorem cornerWitness_iff_from (b : Braid) (base : Bool) (witness : List (Fin b.word.length)) :
    CornerMergeWitness b base witness ↔ MergeWitnessFrom b (fun _ => base) witness := by
  match witness with
  | [i] => exact not_congr (cornerLoop_iff_tails b base i)
  | [i,j] =>
    change CornerLoopConflict b base i j ↔ _
    unfold CornerLoopConflict
    rw [cornerLoop_iff_tails b base i, cornerLoop_iff_tails b base j]
    rfl
  | [] | _ :: _ :: _ :: _ => rfl

private theorem witness_count {b : Braid} {base : Bool} {witness : List (Fin b.word.length)}
    (h : CornerMergeWitness b base witness) :
    componentCount (rows b.word (switchedCode base witness)) + 2 =
      componentCount (cornerRows b.word base) + witness.length :=
  mergeWitnessFrom_count ((cornerWitness_iff_from b base witness).mp h)

private theorem witness_perm_of_not_independent {b : Braid} {base : Bool} {chosen : List (Fin b.word.length)}
    (nd : chosen.Nodup) (nonindependent : ¬ CornerIndependent b base chosen) :
    ∃ witness rest, chosen.Perm (rest ++ witness) ∧ CornerMergeWitness b base witness := by
  have no : ¬ IndependentSwitchesFrom b (fun _ => base) chosen := fun h =>
    nonindependent ((maximal_switches_iff_independent nd).mp ((maximal_switches_from_iff_independent nd).mpr h))
  obtain ⟨witness,rest,perm,marked⟩ := mergeWitnessFrom_of_not_independent no
  exact ⟨witness,rest,perm,(cornerWitness_iff_from b base witness).mpr marked⟩

/-- A selection can be processed by first switching a minimal merge
witness, then switching pairwise compatible loops in that new smoothing. -/
def CornerSingleMerge (b : Braid) (base : Bool) (chosen : List (Fin b.word.length)) : Prop :=
  ∃ witness rest, chosen.Perm (rest ++ witness) ∧ CornerMergeWitness b base witness ∧
    IndependentSwitchesFrom b (switchedCode base witness) rest

/-- A circle deficit of two is equivalent to having a minimal witness
for the sole merge and an independent remainder in the switched state. -/
theorem cornerSingleMerge_iff_count (b : Braid) (base : Bool) (chosen : List (Fin b.word.length))
    (nd : chosen.Nodup) : CornerSingleMerge b base chosen ↔
    componentCount (rows b.word (switchedCode base chosen)) + 2 =
      componentCount (cornerRows b.word base) + chosen.length := by
  have relative {witness rest : List (Fin b.word.length)} (perm : chosen.Perm (rest ++ witness))
      (marked : CornerMergeWitness b base witness) :
      (componentCount (rows b.word (switchedCode base chosen)) + 2 =
        componentCount (cornerRows b.word base) + chosen.length) ↔
        IndependentSwitchesFrom b (switchedCode base witness) rest := by
    have allDistinct := perm.nodup_iff.mp nd
    have restDistinct := (List.nodup_append.mp allDistinct).1
    have loss := witness_count marked
    have size := perm.length_eq
    rw [List.length_append] at size
    have shape : switchedCode base chosen = switchedCodeFrom (switchedCode base witness) rest :=
      (switchedFrom_of_perm (fun _ => base) perm).trans (switchedFrom_append _ rest witness allDistinct)
    rw [shape, ← maximal_switches_from_iff_independent restDistinct]
    unfold MaximalSwitchesFrom
    omega
  constructor
  · rintro ⟨witness,rest,perm,marked,remainder⟩
    exact (relative perm marked).mpr remainder
  · intro count
    have no : ¬ CornerIndependent b base chosen := by
      intro independent
      have max := (maximal_switches_iff_independent nd).mpr independent
      unfold MaximalSwitches at max
      omega
    obtain ⟨witness,rest,perm,marked⟩ := witness_perm_of_not_independent nd no
    exact ⟨witness,rest,perm,marked,(relative perm marked).mp count⟩

/-- The degree `2 * offset` inward from the indicated raw endpoint. -/
def inwardQuantum (b : Braid) (base : Bool) (offset : Nat) : Int :=
  cornerQuantum b base + if base then -(2 * (offset : Int)) else 2 * (offset : Int)

def labelDegreeFromMerges (base : Bool) (free merges offset : Nat) : Int :=
  if base then (free : Int) + 2 * (merges : Int) - 2 * (offset : Int)
  else -(free : Int) - 2 * (merges : Int) + 2 * (offset : Int)

theorem inward_label_degree (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool)
    (offset merges : Nat) (count : componentCount (rows b.word bits) + 2 * merges =
      componentCount (cornerRows b.word base) + (selectedCrossings base bits).length) :
    inwardQuantum b base offset - quantumShift b.word (codeHeight bits) =
      labelDegreeFromMerges base (componentCount (rows b.word bits) - 1) merges offset := by
  rw [selectedCrossings_length] at count
  have height := codeHeight_le bits
  have old := componentCount_positive (cornerRows b.word base)
  have after := componentCount_positive (rows b.word bits)
  cases base
  · simp only [inwardQuantum, cornerQuantum, Bool.false_eq_true, ite_false, lowerDegree, freeCircles_const_code,
      labelDegreeFromMerges, quantumShift, homologicalDegree]
    change componentCount (rows b.word bits) + 2 * merges =
      componentCount (rows b.word (fun _ => false)) + codeHeight bits at count
    change 0 < componentCount (rows b.word (fun _ => false)) at old
    omega
  · simp only [inwardQuantum, cornerQuantum, ite_true, upperDegree, freeCircles_const_code,
      labelDegreeFromMerges, quantumShift, homologicalDegree]
    change componentCount (rows b.word bits) + 2 * merges =
      componentCount (rows b.word (fun _ => true)) + (b.word.length - codeHeight bits) at count
    change 0 < componentCount (rows b.word (fun _ => true)) at old
    omega

private theorem second_degree_from_merges (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool)
    (merges : Nat) (count : componentCount (rows b.word bits) + 2 * merges =
      componentCount (cornerRows b.word base) + (selectedCrossings base bits).length) :
    let free := (componentCount (rows b.word bits) - 1 : Nat)
    secondQuantum b base - quantumShift b.word (codeHeight bits) =
      if base then (free : Int) + 2 * (merges : Int) - 2 else -(free : Int) - 2 * (merges : Int) + 2 := by
  have degree := inward_label_degree b base bits 1 merges count
  have second : inwardQuantum b base 1 = secondQuantum b base := by
    cases base <;> simp [inwardQuantum, cornerQuantum, secondQuantum, Int.sub_eq_add_neg]
  rw [second] at degree
  simpa [labelDegreeFromMerges] using degree

private theorem second_label_count (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool) :
    let chosen := selectedCrossings base bits
    labelCoefficient (componentCount (rows b.word bits) - 1)
        (secondQuantum b base - quantumShift b.word (codeHeight bits)) =
      if CornerIndependent b base chosen then
        ((componentCount (cornerRows b.word base) - 1 : Nat) : Int) + (chosen.length : Int)
      else if CornerSingleMerge b base chosen then 1 else 0 := by
  let chosen := selectedCrossings base bits
  let free := componentCount (rows b.word bits) - 1
  have nd : chosen.Nodup := (List.nodup_finRange _).filter _
  have code : switchedCodeFrom (fun _ => base) chosen = bits := switchedCode_selectedCrossings base bits
  obtain ⟨merges, count⟩ := switchedFrom_deficit_even b (fun _ => base) chosen nd
  rw [code] at count
  change componentCount (rows b.word bits) + 2 * merges =
    componentCount (cornerRows b.word base) + chosen.length at count
  have maxIff : CornerIndependent b base chosen ↔
      componentCount (rows b.word bits) = componentCount (cornerRows b.word base) + chosen.length := by
    rw [← maximal_switches_iff_independent nd]
    unfold MaximalSwitches
    rw [show switchedCode base chosen = bits from code]
  have oneIff := cornerSingleMerge_iff_count b base chosen nd
  rw [show switchedCode base chosen = bits from code] at oneIff
  change CornerSingleMerge b base chosen ↔ componentCount (rows b.word bits) + 2 =
    componentCount (cornerRows b.word base) + chosen.length at oneIff
  have degree := second_degree_from_merges b base bits merges count
  change labelCoefficient free (secondQuantum b base - quantumShift b.word (codeHeight bits)) =
      if CornerIndependent b base chosen then
        ((componentCount (cornerRows b.word base) - 1 : Nat) : Int) + (chosen.length : Int)
      else if CornerSingleMerge b base chosen then 1 else 0
  by_cases zero : merges = 0
  · have reaches : componentCount (rows b.word bits) = componentCount (cornerRows b.word base) + chosen.length := by
      simpa only [zero, Nat.mul_zero, Nat.add_zero] using count
    have maxCount := maxIff.mpr reaches
    have basePositive := componentCount_positive (cornerRows b.word base)
    have weight : (free : Int) = ((componentCount (cornerRows b.word base) - 1 : Nat) : Int) +
        (chosen.length : Int) := by dsimp [free]; omega
    rw [ite_eq_left maxCount, ← weight, degree, zero]
    cases base
    · simpa using (labelCoefficient_second_endpoints free).1
    · simpa using (labelCoefficient_second_endpoints free).2
  · have no : ¬ CornerIndependent b base chosen := fun h => by have eq := maxIff.mp h; omega
    rw [ite_eq_right no]
    by_cases one : merges = 1
    · have loss : componentCount (rows b.word bits) + 2 =
          componentCount (cornerRows b.word base) + chosen.length := by
        simpa only [one, Nat.mul_one] using count
      rw [ite_eq_left (oneIff.mpr loss)]
      exact labelCoefficient_second_eq_one_of_count b base bits loss
    · have more : ¬ CornerSingleMerge b base chosen := fun h => by have eq := oneIff.mp h; omega
      rw [ite_eq_right more, degree]
      apply labelCoefficient_outside
      cases base
      · left
        simp only [Bool.false_eq_true, ite_false]
        omega
      · right
        simp only [ite_true]
        omega

/-- The weight of a single state immediately inside the raw endpoint,
with the common corner sign omitted. -/
noncomputable def cornerSecondWeight (b : Braid) (base : Bool) (chosen : List (Fin b.word.length)) : Int :=
  paritySign (chosen.length : Int) *
    (if CornerIndependent b base chosen then
      ((componentCount (cornerRows b.word base) - 1 : Nat) : Int) + (chosen.length : Int)
    else if CornerSingleMerge b base chosen then 1 else 0)

theorem corner_second_term (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool) :
    cubeEulerTerm b.word (secondQuantum b base) bits =
      cornerSign b base * cornerSecondWeight b base (selectedCrossings base bits) := by
  rw [cubeEulerTerm, corner_term_sign, second_label_count]
  exact Int.mul_assoc _ _ _

/-- The second raw coefficient receives the free-circle multiplicity
from an all-split state and one extremal labeling from a single-merge
state. States with further merges contribute zero. -/
theorem corner_second_coefficient (b : Braid) (base : Bool) :
    reducedChainEulerCoefficient b (secondQuantum b base) = cornerSign b base *
      ((choices b.word.length).attach.map fun c =>
        cornerSecondWeight b base (selectedCrossings base (codeOfChoice c))).sum := by
  rw [reducedEuler_sum_codes,
    List.map_congr_left (fun c _ => corner_second_term b base (codeOfChoice c)), count_map_mul]

private noncomputable def cornerCorrectionWeight (b : Braid) (base : Bool)
    (chosen : List (Fin b.word.length)) : Int :=
  (chosen.length : Int) * cornerIndependentWeight b base chosen +
    if CornerSingleMerge b base chosen then paritySign (chosen.length : Int) else 0

/-- The signed size moment of the corner independent sets plus the
signed count of states with exactly one merge. -/
noncomputable def cornerSecondCorrection (b : Braid) (base : Bool) : Int :=
  ((choices b.word.length).attach.map fun c =>
    cornerCorrectionWeight b base (selectedCrossings base (codeOfChoice c))).sum

private theorem weight_decomposition (b : Braid) (base : Bool) (chosen : List (Fin b.word.length))
    (nd : chosen.Nodup) :
    cornerSecondWeight b base chosen =
      ((componentCount (cornerRows b.word base) - 1 : Nat) : Int) * cornerIndependentWeight b base chosen +
        cornerCorrectionWeight b base chosen := by
  by_cases ind : CornerIndependent b base chosen
  · have noMerge : ¬ CornerSingleMerge b base chosen := by
      intro merge
      have tooFew := (cornerSingleMerge_iff_count b base chosen nd).mp merge
      have maximal := (maximal_switches_iff_independent nd).mpr ind
      unfold MaximalSwitches at maximal
      omega
    simp only [cornerSecondWeight, cornerIndependentWeight, cornerCorrectionWeight, ind, noMerge,
      ite_true, ite_false, Int.add_zero, Int.mul_add]
    rw [Int.mul_comm (paritySign _) ((componentCount (cornerRows b.word base) - 1 : Nat) : Int),
      Int.mul_comm (paritySign _) (chosen.length : Int)]
  · by_cases merge : CornerSingleMerge b base chosen <;>
      simp [cornerSecondWeight, cornerIndependentWeight, cornerCorrectionWeight, ind, merge]

private theorem sum_map_add (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Separate the corner's free-circle term from the signed size moment
and the signed single-merge count. -/
theorem corner_second_coefficient_eq_correction (b : Braid) (base : Bool) :
    reducedChainEulerCoefficient b (secondQuantum b base) =
      ((componentCount (cornerRows b.word base) - 1 : Nat) : Int) *
        reducedChainEulerCoefficient b (cornerQuantum b base) + cornerSign b base * cornerSecondCorrection b base := by
  rw [corner_second_coefficient, corner_endpoint_coeff_eq_independent_sum]
  unfold cornerSecondCorrection cornerIndependentSum
  rw [List.map_congr_left (fun c _ => weight_decomposition b base (selectedCrossings base (codeOfChoice c))
    ((List.nodup_finRange _).filter _)), sum_map_add, count_map_mul, Int.mul_add]
  simp only [Int.mul_left_comm]

/-- At either corner, the Jones polynomial 1 fixes the signed
single-merge correction from the two raw degrees. -/
theorem corner_second_correction_of_unit (b : Braid) (base : Bool)
    (unit : jonesCoefficient b = oneCoefficient) :
    cornerSign b base * cornerSecondCorrection b base = oneCoefficient (secondQuantum b base) -
      ((componentCount (cornerRows b.word base) - 1 : Nat) : Int) * oneCoefficient (cornerQuantum b base) := by
  have relation := corner_second_coefficient_eq_correction b base
  rw [(jonesCoefficient_eq_one_iff b).mp unit] at relation
  omega

/-- For a Jones polynomial of 1 with a raw endpoint at degree zero,
the signed correction cancels the number of free circles at the corner. -/
theorem corner_second_correction_of_unit_at_zero_endpoint (b : Braid) (base : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (degree : cornerQuantum b base = 0) :
    cornerSign b base * cornerSecondCorrection b base = -((componentCount (cornerRows b.word base) - 1 : Nat) : Int) := by
  have different : secondQuantum b base ≠ 0 := by
    intro eq
    cases base <;> simp [cornerQuantum, secondQuantum] at eq degree <;> omega
  rw [corner_second_correction_of_unit b base unit, degree]
  simp [oneCoefficient, different]

end Jones.Khovanov.Adequacy
