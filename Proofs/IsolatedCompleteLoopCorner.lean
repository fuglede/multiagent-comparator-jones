import Proofs.CompleteLoopCornerDetection
import Proofs.IsolatedConflictRankEuler

/-! The first two coefficients after isolated loops are removed from a complete bipartite core. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube
open scoped Classical

private theorem sum_independent_weight_of_complete_core (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length))
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j) :
    sumOverSubsets (cornerIndependentWeight b base) (left ++ right) = -1 := by
  rw [subsetSum_append, ← subsetSum_nonempty_parity leftNonempty]
  apply subsetSum_congr left
  intro picked subset
  rw [sum_over_other_side b base side picked right
    (fun i hi => mem_cornerLoopSide.mpr (leftSide i (subset hi)))
    (fun j hj => mem_cornerLoopSide.mpr (rightSide j hj))]
  have covers : CornerLoopCovers b base picked right ↔ picked ≠ [] := by
    constructor
    · intro cover empty
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil right rightNonempty
      obtain ⟨i, hi, _⟩ := cover j hj
      exact List.not_mem_nil (empty ▸ hi)
    · intro nonempty j hj
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil picked nonempty
      exact ⟨i, hi, complete i (subset hi) j hj⟩
  rw [covers]
  by_cases empty : picked = [] <;> simp [empty]

/-- A nonempty complete bipartite core contributes a nonzero endpoint,
shifted inward by two quantum degrees for each isolated crossing. The
next coefficient records which sides of the core are singletons. -/
theorem shifted_coefficients_of_complete_loop_core (b : Braid) (knot : IsKnot b) (base side : Bool)
    (removed left right : List (Fin b.word.length))
    (partition : (removed ++ (left ++ right)).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j) :
    let shift : Int := (if base then 2 else -2) * removed.length
    let sign := paritySign (removed.length : Int) * cornerSign b base
    reducedChainEulerCoefficient b (cornerQuantum b base - shift) = -sign ∧
    reducedChainEulerCoefficient b (secondQuantum b base - shift) =
      sign * (1 - (if left.length = 1 then 1 else 0) - (if right.length = 1 then 1 else 0)) := by
  let core := left ++ right
  let shift : Int := (if base then 2 else -2) * removed.length
  have coreLoops (j) (hj : j ∈ core) : CornerLoop b base j :=
    (List.mem_append.mp hj).elim (fun h => (leftSide j h).1) (fun h => (rightSide j h).1)
  have allLoops (j) : CornerLoop b base j :=
    (List.mem_append.mp (partition.mem_iff.mpr (List.mem_finRange j))).elim
      (fun h => (isolated j h).1) (coreLoops j)
  have nd := (List.sublist_append_right removed core).nodup
    (partition.nodup_iff.mpr (List.nodup_finRange _))
  have shifted (q : Int) : reducedChainEulerCoefficient b (q - shift) =
      paritySign (removed.length : Int) *
        sumOverSubsets (fun chosen => cubeEulerTerm b.word q (switchedCode base chosen)) core := by
    rw [euler_eq_subset_sum_after_removing_isolated b base (q - shift) removed core partition isolated coreLoops]
    rw [show q - shift + (if base then 2 else -2) * removed.length = q from Int.sub_add_cancel q shift]
  dsimp only
  constructor
  · rw [shifted]
    have sum : sumOverSubsets (fun chosen => cubeEulerTerm b.word (cornerQuantum b base)
          (switchedCode base chosen)) core =
        cornerSign b base * sumOverSubsets (cornerIndependentWeight b base) core := by
      rw [← subsetSum_mul]
      apply subsetSum_congr_sublist core
      intro chosen sub
      rw [corner_endpoint_term_independent,
        cornerIndependentWeight_perm b base (selectedCrossings_switched_perm base chosen (sub.nodup nd))]
    rw [sum, sum_independent_weight_of_complete_core b base side left right
      leftSide rightSide leftNonempty rightNonempty complete, Int.mul_neg, Int.mul_neg, Int.mul_one]
  · rw [shifted]
    have sum : sumOverSubsets (fun chosen => cubeEulerTerm b.word (secondQuantum b base)
          (switchedCode base chosen)) core = cornerSign b base * sumOverSubsets (cornerSecondWeight b base) core := by
      rw [← subsetSum_mul]
      apply subsetSum_congr_sublist core
      intro chosen sub
      rw [corner_second_term,
        cornerSecondWeight_perm b base (selectedCrossings_switched_perm base chosen (sub.nodup nd))]
    rw [sum, sum_cornerSecondWeight_of_complete_selection b base side left right nd leftSide rightSide
      leftNonempty rightNonempty complete (corner_circleCount_eq_one_of_all_loops b knot base allLoops), Int.mul_assoc]

/-- For a unit-Jones knot, a complete bipartite core has exactly one
singleton side, and its shifted endpoint is at quantum degree zero. -/
theorem singleton_side_of_complete_loop_core_of_unit (b : Braid) (knot : IsKnot b) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (removed left right : List (Fin b.word.length))
    (partition : (removed ++ (left ++ right)).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j) :
    cornerQuantum b base = (if base then 2 else -2) * removed.length ∧
      ((left.length = 1 ∧ right.length ≠ 1) ∨ (left.length ≠ 1 ∧ right.length = 1)) := by
  let shift : Int := (if base then 2 else -2) * removed.length
  obtain ⟨endpoint, second⟩ := shifted_coefficients_of_complete_loop_core b knot base side removed left right
    partition isolated leftSide rightSide leftNonempty rightNonempty complete
  have normalized := (jonesCoefficient_eq_one_iff b).mp unit
  have signed (q : Int) : paritySign q ≠ 0 := by unfold paritySign; split <;> decide
  have signNZ : paritySign (removed.length : Int) * cornerSign b base ≠ 0 :=
    Int.mul_ne_zero (signed _) (signed _)
  have degree : cornerQuantum b base = shift := by
    apply Classical.byContradiction
    intro unequal
    have notZero : cornerQuantum b base - shift ≠ 0 := by omega
    rw [normalized, oneCoefficient, ite_eq_right notZero] at endpoint
    omega
  have nextDegree : secondQuantum b base - shift ≠ 0 := by
    cases base <;> simp [secondQuantum, cornerQuantum] at degree ⊢ <;> omega
  rw [normalized, oneCoefficient, ite_eq_right nextDegree] at second
  have vanishes := (Int.mul_eq_zero.mp second.symm).resolve_left signNZ
  refine ⟨degree, ?_⟩
  by_cases l : left.length = 1 <;> by_cases r : right.length = 1 <;> simp [l, r] at vanishes ⊢

/-- When a unit-Jones knot has an all-loop corner whose conflict graph
consists of isolated crossings and a nonempty complete bipartite core,
the core has one crossing on one side and two on the other. -/
theorem complete_loop_core_sizes_of_unit (b : Braid) (knot : IsKnot b) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (removed left right : List (Fin b.word.length))
    (partition : (removed ++ (left ++ right)).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j) :
    (left.length = 1 ∧ right.length = 2) ∨ (left.length = 2 ∧ right.length = 1) := by
  obtain ⟨degree, sizes⟩ := singleton_side_of_complete_loop_core_of_unit b knot base side unit
    removed left right partition isolated leftSide rightSide leftNonempty rightNonempty complete
  have allLoops (j) : CornerLoop b base j := by
    rcases List.mem_append.mp (partition.mem_iff.mpr (List.mem_finRange j)) with h | h
    · exact (isolated j h).1
    exact (List.mem_append.mp h).elim (fun h => (leftSide j h).1) (fun h => (rightSide j h).1)
  have oneCircle := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have otherSize (tag : Bool) (singleton other : List (Fin b.word.length))
      (order : (removed ++ (singleton ++ other)).Perm (List.finRange b.word.length))
      (singletonSide : ∀ i ∈ singleton, CornerLoop b base i ∧ crossingTag b base i = tag)
      (otherSide : ∀ j ∈ other, CornerLoop b base j ∧ crossingTag b base j = !tag)
      (single : singleton.length = 1) (nonempty : other ≠ []) (notSingle : other.length ≠ 1)
      (edges : ∀ i ∈ singleton, ∀ j ∈ other, CornerLoopConflict b base i j) : other.length = 2 := by
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp single
    have order' : (removed ++ (i :: other)).Perm (List.finRange b.word.length) := order
    have nd := (List.sublist_append_right removed (i :: other)).nodup
      (order'.nodup_iff.mpr (List.nodup_finRange _))
    have iSide := singletonSide i (List.mem_singleton_self i)
    have positive := List.length_pos_iff.mpr nonempty
    apply Classical.byContradiction
    intro notTwo
    have large : 3 ≤ other.length := by omega
    let offset : Int := 2 * ((other.length : Int) - 1)
    let q : Int := if base then -offset else offset
    have qNZ : q ≠ 0 := by cases base <;> dsimp [q, offset] <;> omega
    have shifted := euler_eq_subset_sum_after_removing_isolated b base q removed (i :: other)
      order' isolated (fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq.symm ▸ iSide.1) (fun h => (otherSide j h).1))
    have inward := inward_sum_of_complete_selection_with_singleton b base tag i other nd iSide otherSide
      oneCircle large (edges i (List.mem_singleton_self i))
    dsimp only at inward
    rw [Int.add_comm q, ← degree] at shifted
    change reducedChainEulerCoefficient b q = paritySign (removed.length : Int) *
      sumOverSubsets (fun chosen => cubeEulerTerm b.word (cornerQuantum b base + q)
        (switchedCode base chosen)) (i :: other) at shifted
    rw [inward, (jonesCoefficient_eq_one_iff b).mp unit, oneCoefficient, ite_eq_right qNZ] at shifted
    have signNZ (p : Int) : paritySign p ≠ 0 := by unfold paritySign; split <;> decide
    exact (Int.mul_ne_zero (signNZ _) (Int.mul_ne_zero (signNZ _) (signNZ _))) shifted.symm
  rcases sizes with ⟨l, r⟩ | ⟨l, r⟩
  · exact Or.inl ⟨l, otherSize side left right partition leftSide rightSide l rightNonempty r complete⟩
  · have swapped := ((List.perm_append_comm (l₁ := right) (l₂ := left)).append_left removed).trans partition
    have two := otherSize (!side) right left swapped rightSide (by simpa using leftSide) r leftNonempty l
      (fun j hj i hi => (cornerLoopConflict_symm b base i j).mp (complete i hi j hj))
    exact Or.inr ⟨two, r⟩

end Jones.Khovanov.Adequacy
