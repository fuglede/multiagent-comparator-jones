import Proofs.CornerSingleMerge

/-! Small witnesses for a prescribed number of merges, from any smoothing. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube ResolutionComponents
open scoped Classical

private theorem extract_merge_witness (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (k : Nat)
    (bound : componentCount (rows b.word (switchedCodeFrom initial chosen)) + 2 * k ≤
      componentCount (rows b.word initial) + chosen.length) :
    ∃ support rest, chosen.Perm (rest ++ support) ∧ support.length ≤ 2 * k ∧
      componentCount (rows b.word (switchedCodeFrom initial support)) + 2 * k =
        componentCount (rows b.word initial) + support.length := by
  induction k generalizing initial chosen with
  | zero => exact ⟨[], chosen, by simp, by simp, by simp⟩
  | succ k ih =>
    have obstruction : ¬ IndependentSwitchesFrom b initial chosen := by
      intro ind
      have max := (maximal_switches_from_iff_independent nd).mpr ind
      unfold MaximalSwitchesFrom at max
      omega
    obtain ⟨first,rest,perm,witness⟩ := mergeWitnessFrom_of_not_independent obstruction
    have firstLoss := mergeWitnessFrom_count witness
    have firstSize := mergeWitnessFrom_length_le_two witness
    have splitNodup := perm.nodup_iff.mp nd
    have restNodup := (List.nodup_append.mp splitNodup).1
    have size := perm.length_eq
    rw [List.length_append] at size
    have restBound : componentCount (rows b.word (switchedCodeFrom (switchedCodeFrom initial first) rest)) + 2 * k ≤
        componentCount (rows b.word (switchedCodeFrom initial first)) + rest.length := by
      rw [← switchedFrom_append initial rest first splitNodup, ← switchedFrom_of_perm initial perm]
      omega
    obtain ⟨next,unused,restPerm,nextSize,nextLoss⟩ :=
      ih (switchedCodeFrom initial first) rest restNodup restBound
    have reordered : chosen.Perm (unused ++ (next ++ first)) := by
      simpa only [List.append_assoc] using perm.trans (restPerm.append_right first)
    have unionNodup := (List.nodup_append.mp (reordered.nodup_iff.mp nd)).2.1
    refine ⟨next ++ first,unused,reordered,?_,?_⟩
    · rw [List.length_append]
      omega
    · rw [switchedFrom_append initial next first unionNodup, List.length_append]
      omega

/-- If a switching selection accounts for at least `k` merges, then a
subselection of at most `2 * k` switches accounts for exactly `k`. -/
theorem merge_witness_sublist (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (k : Nat)
    (bound : componentCount (rows b.word (switchedCodeFrom initial chosen)) + 2 * k ≤
      componentCount (rows b.word initial) + chosen.length) :
    ∃ support, support.Sublist chosen ∧ support.length ≤ 2 * k ∧
      componentCount (rows b.word (switchedCodeFrom initial support)) + 2 * k =
        componentCount (rows b.word initial) + support.length := by
  obtain ⟨support,rest,perm,size,count⟩ := extract_merge_witness b initial chosen nd k bound
  obtain ⟨sub,order,isSub⟩ := List.exists_perm_sublist (List.sublist_append_right rest support) perm.symm
  refine ⟨sub,isSub,by simpa only [order.length_eq] using size,?_⟩
  rw [switchedFrom_of_perm initial order, order.length_eq]
  exact count

/-- An exact `k`-merge witness of size at most `2 * k` contained in a
switching selection. The tested circle count involves just the witness. -/
def HasSmallMergeWitness (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (k : Nat) : Prop :=
  ∃ support, support.Sublist chosen ∧ support.length ≤ 2 * k ∧
    componentCount (rows b.word (switchedCodeFrom initial support)) + 2 * k =
      componentCount (rows b.word initial) + support.length

/-- The small-witness test is equivalent to having at least `k` merges. -/
theorem hasSmallMergeWitness_iff (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (k : Nat) :
    HasSmallMergeWitness b initial chosen k ↔
      componentCount (rows b.word (switchedCodeFrom initial chosen)) + 2 * k ≤
        componentCount (rows b.word initial) + chosen.length := by
  constructor
  · rintro ⟨support,sub,_,loss⟩
    obtain ⟨extra,order⟩ := sub.exists_perm_append
    have reordered := order.trans (List.perm_append_comm (l₁ := support) (l₂ := extra))
    have size := reordered.length_eq
    rw [List.length_append] at size
    have bound := extra_switches_bound_from b.word initial support extra
    rw [switchedFrom_of_perm initial reordered]
    omega
  · exact merge_witness_sublist b initial chosen nd k

/-- Enumerate sublists of length at most `limit`, stopping the branch
that keeps an entry when its budget is exhausted. -/
def sublistsUpTo : List α → Nat → List (List α)
  | [], _ => [[]]
  | _ :: _, 0 => [[]]
  | x :: xs, limit + 1 => sublistsUpTo xs (limit + 1) ++ (sublistsUpTo xs limit).map (x :: ·)

theorem mem_sublistsUpTo {chosen support : List α} (limit : Nat) :
    support ∈ sublistsUpTo chosen limit ↔ support.Sublist chosen ∧ support.length ≤ limit := by
  induction chosen generalizing limit support with
  | nil => simp [sublistsUpTo, List.sublist_nil]; intro same; simp [same]
  | cons x xs ih =>
    cases limit with
    | zero => simp [sublistsUpTo]; intro empty; simp [empty]
    | succ k =>
      rw [sublistsUpTo, List.mem_append, List.mem_map, ih k.succ]
      constructor
      · rintro (⟨sub, size⟩ | ⟨rest, mem, rfl⟩)
        · exact ⟨sub.cons x, size⟩
        · obtain ⟨sub, size⟩ := (ih k).mp mem
          exact ⟨sub.cons_cons x, Nat.succ_le_succ size⟩
      · intro h
        rcases List.sublist_cons_iff.mp h.1 with sub | ⟨rest, rfl, sub⟩
        · exact .inl ⟨sub,h.2⟩
        · exact .inr ⟨rest,(ih k).mpr ⟨sub,Nat.le_of_succ_le_succ h.2⟩,rfl⟩

/-- Test witnesses by counting circles only on the bounded sublists. -/
def hasSmallMergeWitnessBool (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (k : Nat) : Bool :=
  let initialCircles := componentCount (rows b.word initial)
  (sublistsUpTo chosen (2 * k)).any fun support =>
    componentCount (rows b.word (switchedCodeFrom initial support)) + 2 * k == initialCircles + support.length

@[simp] theorem hasSmallMergeWitnessBool_iff (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (k : Nat) :
    hasSmallMergeWitnessBool b initial chosen k = true ↔ HasSmallMergeWitness b initial chosen k := by
  simp only [hasSmallMergeWitnessBool, List.any_eq_true, mem_sublistsUpTo, beq_iff_eq,
    HasSmallMergeWitness, and_assoc]

/-- Recover any merge count up to `limit` by searching for the last
successful witness test. A count above the limit gives `none`. -/
def mergeCountUpTo (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (limit : Nat) : Option Nat :=
  (List.range (limit + 1)).find? (fun k =>
    hasSmallMergeWitnessBool b initial chosen k && !hasSmallMergeWitnessBool b initial chosen (k + 1))

theorem mergeCountUpTo_eq (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (limit merges : Nat)
    (count : componentCount (rows b.word (switchedCodeFrom initial chosen)) + 2 * merges =
      componentCount (rows b.word initial) + chosen.length) :
    mergeCountUpTo b initial chosen limit = if merges ≤ limit then some merges else none := by
  let test (k : Nat) := hasSmallMergeWitnessBool b initial chosen k &&
    !hasSmallMergeWitnessBool b initial chosen (k + 1)
  have exactTest (k : Nat) : test k = true ↔ k = merges := by
    simp only [test, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hasSmallMergeWitnessBool_iff,
      hasSmallMergeWitness_iff b initial chosen nd k,
      hasSmallMergeWitness_iff b initial chosen nd (k + 1)]
    omega
  change (List.range (limit + 1)).find? test = _
  cases eq : (List.range (limit + 1)).find? test with
  | none =>
    have above : ¬ merges ≤ limit := by
      intro le
      exact (List.find?_eq_none.mp eq merges (List.mem_range.mpr (by omega))) ((exactTest merges).mpr rfl)
    simp [above]
  | some k =>
    have actual := (exactTest k).mp (List.find?_some eq)
    have le : k < limit + 1 := List.mem_range.mp (List.mem_of_find?_eq_some eq)
    subst k
    simp [show merges ≤ limit by omega]

private theorem inward_label_outside (base : Bool) (free merges offset : Nat) (tooMany : offset < merges) :
    labelCoefficient free (labelDegreeFromMerges base free merges offset) = 0 := by
  apply labelCoefficient_outside
  cases base
  · left
    simp only [labelDegreeFromMerges, Bool.false_eq_true, ite_false]
    omega
  · right
    simp only [labelDegreeFromMerges, ite_true]
    omega

/-- Contribution of a selected switching set, with the corner sign
omitted. Only witnesses with at most `2 * (offset + 1)` switches are
needed to compute this weight. -/
def cornerInwardWeight (b : Braid) (base : Bool) (offset : Nat)
    (chosen : List (Fin b.word.length)) : Int :=
  match mergeCountUpTo b (fun _ => base) chosen offset with
  | none => 0
  | some merges =>
    let free := componentCount (cornerRows b.word base) + chosen.length - (2 * merges + 1)
    paritySign (chosen.length : Int) * labelCoefficient free (labelDegreeFromMerges base free merges offset)

/-- Evaluate the coefficient from the short-switch circle counts and
the corner sign. The outer sum still runs over all switching sets. -/
def cornerInwardCoefficient (b : Braid) (base : Bool) (offset : Nat) : Int := cornerSign b base *
  ((choices b.word.length).attach.map fun c =>
    cornerInwardWeight b base offset (selectedCrossings base (codeOfChoice c))).sum

/-- The coefficient at distance `2 * offset` inward is fixed by the
corner sign and circle counts on switch sets of size at most
`2 * (offset + 1)`, including the empty switch set. -/
theorem corner_inward_coefficient (b : Braid) (base : Bool) (offset : Nat) :
    reducedChainEulerCoefficient b (inwardQuantum b base offset) = cornerInwardCoefficient b base offset := by
  have term (bits : Fin b.word.length → Bool) :
      cubeEulerTerm b.word (inwardQuantum b base offset) bits =
        cornerSign b base * cornerInwardWeight b base offset (selectedCrossings base bits) := by
    let chosen := selectedCrossings base bits
    have nd : chosen.Nodup := (List.nodup_finRange _).filter _
    have code : switchedCodeFrom (fun _ => base) chosen = bits := switchedCode_selectedCrossings base bits
    obtain ⟨merges, count⟩ := switchedFrom_deficit_even b (fun _ => base) chosen nd
    have recovered := mergeCountUpTo_eq b (fun _ => base) chosen nd offset merges count
    rw [code] at count
    change componentCount (rows b.word bits) + 2 * merges =
      componentCount (cornerRows b.word base) + chosen.length at count
    rw [cubeEulerTerm, corner_term_sign, inward_label_degree b base bits offset merges count]
    unfold cornerInwardWeight
    rw [recovered]
    by_cases included : merges ≤ offset
    · have free : componentCount (rows b.word bits) - 1 =
          componentCount (cornerRows b.word base) + chosen.length - (2 * merges + 1) := by omega
      rw [ite_eq_left included, free]
      exact Int.mul_assoc _ _ _
    · rw [ite_eq_right included, inward_label_outside _ _ _ _ (by omega), Int.mul_zero, Int.mul_zero]
  rw [cornerInwardCoefficient, reducedEuler_sum_codes, List.map_congr_left (fun c _ => term (codeOfChoice c)), count_map_mul]

/-- At the corresponding Laurent degree the normalized Jones
coefficient includes the quantum-degree parity sign. -/
theorem jones_coefficient_at_inwardQuantum (b : Braid) (base : Bool) (offset : Nat) :
    jonesCoefficient b (-2 * inwardQuantum b base offset) =
      paritySign (inwardQuantum b base offset) * cornerInwardCoefficient b base offset := by
  rw [jonesCoefficient_at_quantumDegree, corner_inward_coefficient]

/-- The last offset from the lower raw endpoint that is within the
raw degree interval. -/
def inwardOffsetBound (b : Braid) : Nat := ((upperDegree b - lowerDegree b) / 2).toNat

/-- A finite unit-Jones criterion using the lower endpoint, the parity
of its support, and the coefficients from the bounded-witness formula. -/
theorem jones_unit_iff_inward_coefficients (b : Braid) : jonesCoefficient b = oneCoefficient ↔
    lowerDegree b ≤ 0 ∧ 0 ≤ upperDegree b ∧ quantumParity b = 0 ∧
      ∀ offset ≤ inwardOffsetBound b,
        cornerInwardCoefficient b false offset = oneCoefficient (inwardQuantum b false offset) := by
  rw [jonesCoefficient_eq_one_iff]
  constructor
  · intro unit
    have atZero : reducedChainEulerCoefficient b 0 = 1 := by rw [unit]; rfl
    have lower : lowerDegree b ≤ 0 := by
      by_cases good : lowerDegree b ≤ 0
      · exact good
      · have zero := corner_euler_zero_beyond b false 0 (by
          change 0 < lowerDegree b
          omega)
        omega
    have upper : 0 ≤ upperDegree b := by
      by_cases good : 0 ≤ upperDegree b
      · exact good
      · have zero := corner_euler_zero_beyond b true 0 (by
          change upperDegree b < 0
          omega)
        omega
    have parity : quantumParity b = 0 := by
      by_cases good : quantumParity b = 0
      · exact good
      · have zero := chainEulerCoefficient_zero_outside_parity b 0 (by simpa using Ne.symm good)
        omega
    exact ⟨lower,upper,parity,fun offset _ => by rw [← corner_inward_coefficient, unit]⟩
  · rintro ⟨lower,upper,parity,coeffs⟩
    funext j
    by_cases below : j < lowerDegree b
    · rw [corner_euler_zero_beyond b false j below]
      simp [oneCoefficient, show j ≠ 0 by omega]
    by_cases above : upperDegree b < j
    · rw [corner_euler_zero_beyond b true j above]
      simp [oneCoefficient, show j ≠ 0 by omega]
    by_cases mismatch : j % 2 ≠ quantumParity b
    · rw [chainEulerCoefficient_zero_outside_parity b j mismatch]
      simp [oneCoefficient, show j ≠ 0 by omega]
    have residue : (lowerDegree b) % 2 = quantumParity b := by
      unfold lowerDegree quantumParity
      omega
    let offset := ((j - lowerDegree b) / 2).toNat
    have within : offset ≤ inwardOffsetBound b :=
      Int.toNat_le_toNat (Int.ediv_le_ediv (by decide) (by omega))
    have same : inwardQuantum b false offset = j := by
      simp only [inwardQuantum, cornerQuantum, Bool.false_eq_true, ite_false, offset]
      omega
    rw [← same, corner_inward_coefficient]
    exact coeffs offset within

end Jones.Khovanov.Adequacy
