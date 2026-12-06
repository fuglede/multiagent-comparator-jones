import Proofs.IsolatedLoopPersistence
import Proofs.CornerConflictCovers

/-! Pair the cube states at an isolated crossing of an all-loop corner. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube

private theorem toggle_height_of_zero {m : Nat} (bits : Fin m → Bool) (i : Fin m) (zero : bits i = false) :
    codeHeight (toggle bits i) = codeHeight bits + 1 := by
  have same : toggle bits i = raise bits i := by
    funext j
    by_cases eq : j = i
    · subst j
      simp [toggle, zero]
    · simp [toggle, raise, eq]
  rw [same, codeHeight_raise bits i zero]

/-- When a switch splits, the two states' Euler terms combine to the
negative of the original term shifted two quantum degrees. -/
theorem cubeEuler_pair_of_split (b : Braid) (q : Int) (bits : Fin b.word.length → Bool) (i : Fin b.word.length)
    (loop : LoopAt b bits i) :
    cubeEulerTerm b.word q bits + cubeEulerTerm b.word q (toggle bits i) =
      -cubeEulerTerm b.word (q + (if bits i then 2 else -2)) bits := by
  let shifted : Int := if bits i then -1 else 1
  have height : (codeHeight (toggle bits i) : Int) = (codeHeight bits : Int) + shifted := by
    cases bit : bits i
    · simp [shifted, bit, toggle_height_of_zero bits i bit]
    · have off : toggle bits i i = false := by simp [toggle, bit]
      have reset := toggle_height_of_zero (toggle bits i) i off
      rw [toggle_twice] at reset
      simp only [shifted, bit, ite_true]
      omega
  have degree : homologicalDegree b.word (codeHeight (toggle bits i)) =
      homologicalDegree b.word (codeHeight bits) + shifted := by
    unfold homologicalDegree
    rw [height]
    omega
  have quantum : quantumShift b.word (codeHeight (toggle bits i)) = quantumShift b.word (codeHeight bits) + shifted := by
    unfold quantumShift
    rw [degree]
    omega
  have parity : paritySign (homologicalDegree b.word (codeHeight (toggle bits i))) =
      -paritySign (homologicalDegree b.word (codeHeight bits)) := by
    rw [degree, paritySign_add, show paritySign shifted = -1 by
      cases bit : bits i <;> simp [shifted, bit, paritySign]]
    exact Int.mul_neg_one _
  have split := (toggle_splits_iff b.word bits i).mpr loop
  have positive := componentCount_positive (rows b.word bits)
  have free : componentCount (rows b.word (toggle bits i)) - 1 = (componentCount (rows b.word bits) - 1) + 1 := by
    omega
  unfold cubeEulerTerm
  rw [parity, quantum, free, labelCoefficient]
  let s := quantumShift b.word (codeHeight bits)
  let g := labelCoefficient (componentCount (rows b.word bits) - 1)
  let sign := paritySign (homologicalDegree b.word (codeHeight bits))
  change sign * g (q - s) + (-sign) * (g (q - (s + shifted) - 1) + g (q - (s + shifted) + 1)) =
    -(sign * g (q + (if bits i then 2 else -2) - s))
  cases bit : bits i
  · simp only [shifted, bit, Bool.false_eq_true, ite_false]
    rw [show q - (s + 1) - 1 = q + (-2) - s by omega, show q - (s + 1) + 1 = q - s by omega,
      Int.mul_add, Int.neg_mul, Int.neg_mul]
    omega
  · simp only [shifted, bit, ite_true]
    rw [show q - (s + (-1)) - 1 = q - s by omega, show q - (s + (-1)) + 1 = q + 2 - s by omega,
      Int.mul_add, Int.neg_mul, Int.neg_mul]
    omega

theorem sumOverSubsets_erase_isolated_corner_loop (b : Braid) (base : Bool) (q : Int)
    (eligible : List (Fin b.word.length)) {i : Fin b.word.length} (nd : eligible.Nodup)
    (listed : i ∈ eligible) (isolated : IsolatedCornerLoop b base i)
    (loops : ∀ j ∈ eligible, CornerLoop b base j) :
    sumOverSubsets (fun chosen => cubeEulerTerm b.word q (switchedCode base chosen)) eligible =
      -sumOverSubsets (fun chosen => cubeEulerTerm b.word (q + (if base then 2 else -2))
        (switchedCode base chosen)) (eligible.erase i) := by
  let rest := eligible.erase i
  let term (j : Int) (chosen : List (Fin b.word.length)) := cubeEulerTerm b.word j (switchedCode base chosen)
  have stable {left right : List (Fin b.word.length)} (perm : left.Perm right) : term q left = term q right := by
    unfold term
    rw [switched_of_perm base perm]
  have perm : (i :: rest).Perm eligible := (List.perm_cons_erase listed).symm
  rw [← subsetSum_perm perm _ stable]
  change sumOverSubsets (term q) rest + sumOverSubsets (fun picked => term q (i :: picked)) rest =
    -sumOverSubsets (term (q + (if base then 2 else -2))) rest
  rw [← subsetSum_add, ← Int.neg_one_mul, ← subsetSum_mul]
  apply subsetSum_congr rest
  intro picked subset
  have fresh : i ∉ picked := fun hi => nd.not_mem_erase (subset hi)
  have survives := isolated_corner_loop_survives_switches b base picked isolated fresh
    (fun j hj => loops j (List.mem_of_mem_erase (subset hj)))
  have pair := cubeEuler_pair_of_split b q (switchedCode base picked) i survives
  have original : switchedCode base picked i = base := by simp [switchedCode, fresh]
  simpa only [term, switchedCode_cons base picked i fresh, original, Int.neg_one_mul] using pair

/-- At an all-loop corner, summing over the switch at an isolated
crossing is exactly a quantum shift of the cube sum with that switch fixed. -/
theorem euler_eq_shifted_sum_of_isolated_corner_loop (b : Braid) (base : Bool) (q : Int)
    (i : Fin b.word.length) (isolated : IsolatedCornerLoop b base i)
    (allLoops : ∀ j : Fin b.word.length, CornerLoop b base j) :
    reducedChainEulerCoefficient b q =
      -sumOverSubsets (fun chosen => cubeEulerTerm b.word (q + (if base then 2 else -2))
        (switchedCode base chosen)) ((List.finRange b.word.length).erase i) := by
  rw [euler_eq_corner_subset_sum b base q]
  exact sumOverSubsets_erase_isolated_corner_loop b base q _ (List.nodup_finRange _) (List.mem_finRange i)
    isolated (fun j _ => allLoops j)

/-- Sum out every isolated loop while fixing the remaining switch set.
Each isolated loop negates the sum and shifts its quantum argument inward. -/
theorem sumOverSubsets_remove_isolated_corner_loops (b : Braid) (base : Bool) (q : Int)
    (removed core : List (Fin b.word.length)) (nd : (removed ++ core).Nodup)
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (loops : ∀ j ∈ removed ++ core, CornerLoop b base j) :
    sumOverSubsets (fun chosen => cubeEulerTerm b.word q (switchedCode base chosen)) (removed ++ core) =
      paritySign (removed.length : Int) *
        sumOverSubsets (fun chosen => cubeEulerTerm b.word (q + (if base then 2 else -2) * removed.length)
          (switchedCode base chosen)) core := by
  induction removed generalizing q with
  | nil => simp [paritySign]
  | cons i removed ih =>
    have tailND : (removed ++ core).Nodup := (List.nodup_cons.mp nd).2
    have tailIsolated (j) (hj : j ∈ removed) := isolated j (List.mem_cons_of_mem _ hj)
    have tailLoops (j) (hj : j ∈ removed ++ core) := loops j (List.mem_cons_of_mem _ hj)
    have shifted := ih (q + (if base then 2 else -2)) tailND tailIsolated tailLoops
    rw [sumOverSubsets_erase_isolated_corner_loop b base q _ nd
      (List.mem_cons_self (a := i) (l := removed ++ core)) (isolated i List.mem_cons_self) loops]
    rw [List.cons_append, List.erase_cons_head, shifted, List.length_cons, Int.natCast_add,
      Int.natCast_one, paritySign_add_one, Int.neg_mul]
    have shift : q + (if base then (2 : Int) else -2) + (if base then 2 else -2) * removed.length =
        q + (if base then 2 else -2) * ((removed.length : Int) + 1) := by
      rw [Int.mul_add, Int.mul_one]
      omega
    rw [shift]

theorem euler_eq_subset_sum_after_removing_isolated (b : Braid) (base : Bool) (q : Int)
    (removed core : List (Fin b.word.length))
    (partition : (removed ++ core).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (coreLoops : ∀ j ∈ core, CornerLoop b base j) :
    reducedChainEulerCoefficient b q = paritySign (removed.length : Int) *
      sumOverSubsets (fun chosen => cubeEulerTerm b.word (q + (if base then 2 else -2) * removed.length)
        (switchedCode base chosen)) core := by
  have stable {xs ys : List (Fin b.word.length)} (p : xs.Perm ys) :
      cubeEulerTerm b.word q (switchedCode base xs) = cubeEulerTerm b.word q (switchedCode base ys) := by
    rw [switched_of_perm base p]
  rw [euler_eq_corner_subset_sum, ← subsetSum_perm partition _ stable]
  exact sumOverSubsets_remove_isolated_corner_loops b base q removed core
    (partition.nodup_iff.mpr (List.nodup_finRange _)) isolated
    (fun j hj => (List.mem_append.mp hj).elim (fun h => (isolated j h).1) (coreLoops j))

private theorem sumOverSubsets_zero_beyond_isolated_loops (b : Braid) (base : Bool) (q : Int)
    (eligible removed : List (Fin b.word.length)) (eligibleND : eligible.Nodup) (removedND : removed.Nodup)
    (contained : removed ⊆ eligible) (isolated : ∀ j ∈ removed, IsolatedCornerLoop b base j)
    (loops : ∀ j ∈ eligible, CornerLoop b base j)
    (beyond : if base then cornerQuantum b base - 2 * (removed.length : Int) < q
      else q < cornerQuantum b base + 2 * (removed.length : Int)) :
    sumOverSubsets (fun chosen => cubeEulerTerm b.word q (switchedCode base chosen)) eligible = 0 := by
  induction removed generalizing q eligible with
  | nil =>
    have outside : if base then cornerQuantum b base < q else q < cornerQuantum b base := by simpa using beyond
    rw [← subsetSum_zero eligible]
    apply subsetSum_congr
    intro chosen _
    exact cubeEulerTerm_zero_beyond_corner b base q _ outside
  | cons i removed ih =>
    rw [sumOverSubsets_erase_isolated_corner_loop b base q eligible eligibleND (contained List.mem_cons_self)
      (isolated i List.mem_cons_self) loops, Int.neg_eq_zero]
    apply ih _ _ (eligibleND.erase i) (List.nodup_cons.mp removedND).2
    · intro j hj
      have ne : j ≠ i := fun same => (List.nodup_cons.mp removedND).1 (same ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (contained (List.mem_cons_of_mem _ hj))
    · exact fun j hj => isolated j (List.mem_cons_of_mem _ hj)
    · exact fun j hj => loops j (List.mem_of_mem_erase hj)
    · cases base <;> simp at beyond ⊢ <;> omega

/-- Each distinct isolated loop moves the raw support bound two quantum
degrees inward in an all-loop corner. -/
theorem euler_zero_beyond_isolated_corner_loops (b : Braid) (base : Bool) (q : Int)
    (isolated : List (Fin b.word.length)) (nd : isolated.Nodup)
    (isolates : ∀ i ∈ isolated, IsolatedCornerLoop b base i)
    (allLoops : ∀ j : Fin b.word.length, CornerLoop b base j)
    (beyond : if base then cornerQuantum b base - 2 * (isolated.length : Int) < q
      else q < cornerQuantum b base + 2 * (isolated.length : Int)) :
    reducedChainEulerCoefficient b q = 0 := by
  rw [euler_eq_corner_subset_sum b base q]
  exact sumOverSubsets_zero_beyond_isolated_loops b base q _ isolated (List.nodup_finRange _) nd
    (fun _ _ => List.mem_finRange _) isolates (fun j _ => allLoops j) beyond

/-- The unit Jones degree lies inward of the raw endpoint by at least
two quantum degrees per distinct isolated loop of an all-loop corner. -/
theorem isolated_corner_loops_degree_bound_of_unit (b : Braid) (base : Bool)
    (isolated : List (Fin b.word.length)) (nd : isolated.Nodup)
    (isolates : ∀ i ∈ isolated, IsolatedCornerLoop b base i)
    (allLoops : ∀ j : Fin b.word.length, CornerLoop b base j)
    (unit : jonesCoefficient b = oneCoefficient) :
    if base then 2 * (isolated.length : Int) ≤ cornerQuantum b base
    else cornerQuantum b base ≤ -(2 * (isolated.length : Int)) := by
  apply Classical.byContradiction
  intro tooClose
  have beyond : if base then cornerQuantum b base - 2 * (isolated.length : Int) < 0
      else 0 < cornerQuantum b base + 2 * (isolated.length : Int) := by
    cases base <;> simp at tooClose ⊢ <;> omega
  have vanishes := euler_zero_beyond_isolated_corner_loops b base 0 isolated nd isolates allLoops beyond
  rw [(jonesCoefficient_eq_one_iff b).mp unit] at vanishes
  simp [oneCoefficient] at vanishes

end Jones.Khovanov.Adequacy
