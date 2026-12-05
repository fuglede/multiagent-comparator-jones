import Proofs.AdjacentTrace

/-!
# Assemble an unsigned braid word from neighboring traces

To add the next generator, insert its crossings before successive
crossings of its lower neighbor and after the entire lower word.
This realizes the prescribed adjacent trace without changing any
trace between lower generators.
-/

namespace Jones.OverlapPartition

/-- Add generator `k+1` to a word on generators at most `k`.
The bits record the order of the new generator and its lower neighbor. -/
def extendTrace (k : Nat) : List Nat → List Bool → List Nat
  | [], bits => List.replicate (bits.count true) (k+1)
  | i :: w, bits =>
    if i = k then
      List.replicate (bits.takeWhile id).length (k+1) ++
        i :: extendTrace k w ((bits.dropWhile id).drop 1)
    else i :: extendTrace k w bits

private theorem trace_append (k : Nat) (u v : List Nat) :
    unsignedAdjacentTrace k (u ++ v) = unsignedAdjacentTrace k u ++ unsignedAdjacentTrace k v :=
  List.filterMap_append ..

private theorem trace_cons (k i : Nat) (w : List Nat) :
    unsignedAdjacentTrace k (i :: w) =
      if i = k then true :: unsignedAdjacentTrace k w
      else if i+1 = k then false :: unsignedAdjacentTrace k w
      else unsignedAdjacentTrace k w := by
  by_cases high : i = k <;> by_cases low : i+1 = k <;>
    simp [unsignedAdjacentTrace,high,low]

private theorem trace_counts (k : Nat) (w : List Nat) :
    (unsignedAdjacentTrace (k+1) w).count false = w.count k ∧
    (unsignedAdjacentTrace (k+1) w).count true = w.count (k+1) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    by_cases next : i = k+1
    · subst i
      have ne : k+1 ≠ k := by omega
      simp [trace_cons,ih.1,ih.2]
    · by_cases here : i = k
      · subst i
        simp [trace_cons,ih.1,ih.2]
      · have notLow : i+1 ≠ k+1 := by omega
        simp [trace_cons,ih.1,ih.2,here,next]

private theorem low_filter (n : Nat) (w : List Nat) (k : Nat) (less : k < n) :
    unsignedAdjacentTrace k (w.filter fun i => i < n) = unsignedAdjacentTrace k w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases lower : i < n
    · simp [trace_cons,lower,ih]
    · have notHigh : i ≠ k := by omega
      have notLow : i+1 ≠ k := by omega
      simp [trace_cons,lower,notHigh,notLow,ih]

private theorem extend_bounded (k : Nat) (w : List Nat) (bits : List Bool)
    (bound : ∀ i ∈ w, i < k+1) : ∀ i ∈ extendTrace k w bits, i < k+2 := by
  induction w generalizing bits with
  | nil =>
    intro i hi
    have eq := List.eq_of_mem_replicate hi
    omega
  | cons i w ih =>
    have below := bound i List.mem_cons_self
    have tail : ∀ j ∈ w, j < k+1 := fun j hj => bound j (List.mem_cons_of_mem _ hj)
    intro j hj
    by_cases eq : i = k
    · simp only [extendTrace,eq,ite_true,List.mem_append,List.mem_cons] at hj
      rcases hj with rep | rfl | rest
      · have same := List.eq_of_mem_replicate rep
        omega
      · omega
      · exact ih _ tail j rest
    · simp only [extendTrace,eq,ite_false,List.mem_cons] at hj
      rcases hj with rfl | rest
      · omega
      · exact ih _ tail j rest

private theorem extend_lower (k : Nat) (w : List Nat) (bits : List Bool)
    (bound : ∀ i ∈ w, i < k+1) :
    (extendTrace k w bits).filter (· < k+1) = w := by
  induction w generalizing bits with
  | nil => simp [extendTrace]
  | cons i w ih =>
    have below := bound i List.mem_cons_self
    have tail : ∀ j ∈ w, j < k+1 := fun j hj => bound j (List.mem_cons_of_mem _ hj)
    by_cases eq : i = k <;> simp [extendTrace,eq,below,ih _ tail]

private theorem true_prefix (bits : List Bool) :
    List.replicate (bits.takeWhile id).length true = bits.takeWhile id := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b
    · rfl
    · change List.replicate ((bits.takeWhile id).length+1) true = true :: bits.takeWhile id
      rw [List.replicate_succ,ih]

private theorem dropWhile_false (bits : List Bool) (hasFalse : 0 < bits.count false) :
    ∃ tail, bits.dropWhile id = false :: tail := by
  induction bits with
  | nil => simp at hasFalse
  | cons b rest ih =>
    cases b
    · exact ⟨rest,rfl⟩
    · exact ih (by simpa using hasFalse)

private theorem true_of_no_false (bits : List Bool) (zero : bits.count false = 0) :
    List.replicate (bits.count true) true = bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp at zero
    · simp only [List.count_cons_self,List.replicate_succ]
      rw [ih (by simpa using zero)]

private theorem trace_replicate (k length : Nat) :
    unsignedAdjacentTrace (k+1) (List.replicate length (k+1)) = List.replicate length true := by
  induction length with
  | zero => rfl
  | succ length ih =>
    simp [trace_cons,List.replicate_succ,ih]

theorem adjacentTrace_extend_top (k : Nat) (w : List Nat) (bits : List Bool)
    (bound : ∀ i ∈ w, i < k+1) (count : w.count k = bits.count false) :
    unsignedAdjacentTrace (k+1) (extendTrace k w bits) = bits := by
  induction w generalizing bits with
  | nil => exact (trace_replicate ..).trans (true_of_no_false _ count.symm)
  | cons i w ih =>
    have below := bound i List.mem_cons_self
    have tail : ∀ j ∈ w, j < k+1 := fun j hj => bound j (List.mem_cons_of_mem _ hj)
    by_cases eq : i = k
    · subst i
      obtain ⟨rest,split⟩ := dropWhile_false bits (by simp at count; omega)
      have rebuilt : bits.takeWhile id ++ false :: rest = bits := by
        rw [← split,List.takeWhile_append_dropWhile]
      have hCount : w.count k = rest.count false := by
        have h := congrArg (List.count false) rebuilt
        rw [← true_prefix bits] at h
        simp only [List.count_append,List.count_replicate,List.count_cons_self] at h
        simp at h count
        omega
      rw [extendTrace,ite_eq_left rfl,trace_append,trace_replicate,true_prefix]
      rw [split,show (false :: rest).drop 1 = rest from rfl]
      have tag : unsignedAdjacentTrace (k+1) (k :: extendTrace k w rest) =
          false :: unsignedAdjacentTrace (k+1) (extendTrace k w rest) := by
        simp [trace_cons]
      rw [tag,ih _ tail hCount,rebuilt]
    · have notTop : i ≠ k+1 := by omega
      have notLower : i+1 ≠ k+1 := by omega
      rw [extendTrace,ite_eq_right eq]
      simpa only [trace_cons,notTop,notLower,ite_false] using
        ih bits tail (by simpa [List.count_cons_of_ne eq] using count)

/-- Extending the first adjacent trace twice preserves it when its zero count matches the seed. -/
theorem firstTrace_of_extensions (count : Nat) (first second third : List Bool)
    (countEq : first.count false = count) :
    unsignedAdjacentTrace 1 (extendTrace 2 (extendTrace 1
      (extendTrace 0 (List.replicate count 0) first) second) third) = first := by
  let seed := List.replicate count 0
  let lower := extendTrace 0 seed first
  let middle := extendTrace 1 lower second
  have seedBound : ∀ j ∈ seed, j < 1 := by
    intro j member
    rw [(List.mem_replicate.mp member).2]
    decide
  have lowerBound : ∀ j ∈ lower, j < 2 := extend_bounded 0 seed first seedBound
  have middleBound : ∀ j ∈ middle, j < 3 := extend_bounded 1 lower second lowerBound
  change unsignedAdjacentTrace 1 (extendTrace 2 middle third) = first
  rw [← low_filter 3 (extendTrace 2 middle third) 1 (by decide),
    extend_lower 2 middle third middleBound]
  change unsignedAdjacentTrace 1 (extendTrace 1 lower second) = first
  rw [← low_filter 2 (extendTrace 1 lower second) 1 (by decide),
    extend_lower 1 lower second lowerBound]
  exact adjacentTrace_extend_top 0 seed first seedBound (by simp [seed, countEq])

/-- Enumerate possible words from the multiplicities and lists of
allowed adjacent traces. The trace list is indexed by the upper gap. -/
def assembleWords (counts : Nat → Nat) (allowed : Nat → List (List Bool)) : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [List.replicate (counts 0) 0]
  | k+2 => (assembleWords counts allowed (k+1)).flatMap fun w =>
    (allowed (k+1)).map (extendTrace k w)

/-- Every feasible system of adjacent traces occurs in the enumeration.
The representative preserves all multiplicities and every trace. -/
theorem assembly_cover (counts : Nat → Nat) (allowed : Nat → List (List Bool)) (n : Nat)
    (w : List Nat) (bound : ∀ i ∈ w, i < n)
    (multiplicity : ∀ i < n, w.count i = counts i)
    (traces : ∀ k, 0 < k → k < n → unsignedAdjacentTrace k w ∈ allowed k) :
    ∃ v ∈ assembleWords counts allowed n, (∀ i ∈ v, i < n) ∧
      (∀ i < n, v.count i = counts i) ∧
      ∀ k, 0 < k → k < n → unsignedAdjacentTrace k v = unsignedAdjacentTrace k w := by
  induction n generalizing w with
  | zero =>
    exact ⟨[],List.mem_cons_self,by simp,by omega,by omega⟩
  | succ n ih =>
    cases n with
    | zero =>
        refine ⟨List.replicate (counts 0) 0,List.mem_cons_self,?_,?_,by omega⟩
        · intro i hi
          have eq := List.eq_of_mem_replicate hi
          omega
        · intro i hi
          have eq : i = 0 := by omega
          subst i
          simp
    | succ k =>
        let lower := w.filter (· < k+1)
        have lowerBound : ∀ i ∈ lower, i < k+1 := fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
        have lowerCounts (i : Nat) (hi : i < k+1) : lower.count i = counts i :=
          (List.count_filter (by simpa using hi)).trans (multiplicity i (by omega))
        have lowerTraces (i : Nat) (positive : 0 < i) (hi : i < k+1) :
            unsignedAdjacentTrace i lower ∈ allowed i := by
          exact (low_filter (k+1) w i hi).symm ▸ traces i positive (by omega)
        obtain ⟨u,listed,under,countsU,tracesU⟩ := ih lower lowerBound lowerCounts lowerTraces
        let bits := unsignedAdjacentTrace (k+1) w
        let v := extendTrace k u bits
        have accepted : bits ∈ allowed (k+1) := traces _ (by omega) (by omega)
        have top : unsignedAdjacentTrace (k+1) v = bits := adjacentTrace_extend_top k u bits under (by
          rw [countsU k (by omega), (trace_counts k w).1, multiplicity k (by omega)])
        have restricted : v.filter (· < k+1) = u := extend_lower k u bits under
        refine ⟨v,List.mem_flatMap.mpr ⟨u,listed,List.mem_map_of_mem accepted⟩,extend_bounded k u bits under,?_,?_⟩
        · intro i hi
          by_cases last : i = k+1
          · subst i
            rw [← (trace_counts k v).2,top,(trace_counts k w).2]
            exact multiplicity _ hi
          · have lt : i < k+1 := by omega
            have eqCount : (v.filter (· < k+1)).count i = v.count i := List.count_filter (by simpa using lt)
            rw [← eqCount,restricted,countsU i lt]
        · intro i positive hi
          by_cases last : i = k+1
          · subst i
            exact top
          · have lt : i < k+1 := by omega
            rw [← low_filter (k+1) v i lt,restricted,tracesU i positive lt,low_filter (k+1) w i lt]

/-- Assembly never introduces a gap outside the requested width. -/
theorem assembleWords_bounded (counts : Nat → Nat) (allowed : Nat → List (List Bool))
    (n : Nat) {w : List Nat} (member : w ∈ assembleWords counts allowed n) :
    ∀ i ∈ w, i < n := by
  induction n generalizing w with
  | zero =>
    have empty : w = [] := List.mem_singleton.mp member
    simp [empty]
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl := List.mem_singleton.mp member
      intro i hi
      exact (List.eq_of_mem_replicate hi) ▸ Nat.zero_lt_succ 0
    | succ k =>
      obtain ⟨prior,listed,extension⟩ := List.mem_flatMap.mp member
      obtain ⟨trace,_,rfl⟩ := List.mem_map.mp extension
      exact extend_bounded k prior trace (ih listed)

/-- Extending at gap `k+1` preserves each lower adjacent projection. -/
theorem adjacentTrace_extend_below (k j : Nat) (lower : j ≤ k) (w : List Nat) (bits : List Bool) :
    unsignedAdjacentTrace j (extendTrace k w bits) = unsignedAdjacentTrace j w := by
  have discarded (length : Nat) : unsignedAdjacentTrace j (List.replicate length (k+1)) = [] := by
    induction length with
    | zero => rfl
    | succ length ih =>
      simp [List.replicate_succ,trace_cons,ih,show k+1 ≠ j by omega,show k+1+1 ≠ j by omega]
  induction w generalizing bits with
  | nil => exact discarded _
  | cons i w ih =>
    unfold extendTrace
    split
    · simp only [trace_append,discarded,List.nil_append,trace_cons,ih]
    · simp only [trace_cons,ih]

/-- The two counts of an adjacent projection are the counts of its gaps. -/
theorem adjacentTrace_counts (k : Nat) (w : List Nat) :
    (unsignedAdjacentTrace (k+1) w).count false = w.count k ∧
    (unsignedAdjacentTrace (k+1) w).count true = w.count (k+1) := trace_counts k w

/-- Well-sized prescribed projections produce exactly the prescribed counts
and no adjacent projections outside the supplied trace lists. -/
theorem assembly_counts_and_traces (counts : Nat → Nat) (allowed : Nat → List (List Bool))
    (sized : ∀ k, 0 < k → ∀ bits ∈ allowed k,
      bits.count false = counts (k-1) ∧ bits.count true = counts k)
    (n : Nat) {w : List Nat} (listed : w ∈ assembleWords counts allowed n) :
    (∀ i < n, w.count i = counts i) ∧
    ∀ k, 0 < k → k < n → unsignedAdjacentTrace k w ∈ allowed k := by
  induction n generalizing w with
  | zero => exact ⟨by omega,by omega⟩
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl := List.mem_singleton.mp listed
      refine ⟨?_,by omega⟩
      intro i bound
      have eq : i = 0 := by omega
      subst i
      simp
    | succ k =>
      obtain ⟨stem,member,ways⟩ := List.mem_flatMap.mp listed
      obtain ⟨bits,allowedBits,rfl⟩ := List.mem_map.mp ways
      have within := assembleWords_bounded counts allowed (k+1) member
      obtain ⟨countsStem,tracesStem⟩ := ih member
      obtain ⟨low,high⟩ := sized (k+1) (by omega) bits allowedBits
      have top : unsignedAdjacentTrace (k+1) (extendTrace k stem bits) = bits :=
        adjacentTrace_extend_top k stem bits within (by rw [countsStem k (by omega),low]; rfl)
      constructor
      · intro i bound
        by_cases last : i = k+1
        · subst i
          rw [← (trace_counts k (extendTrace k stem bits)).2,top,high]
        · have kept : (decide (i < k+1)) = true := decide_eq_true (by omega)
          rw [← List.count_filter (p := fun j => decide (j < k+1))
              (l := extendTrace k stem bits) kept, extend_lower k stem bits within]
          exact countsStem i (by omega)
      · intro i positive bound
        by_cases last : i = k+1
        · subst i
          rwa [top]
        · rw [adjacentTrace_extend_below k i (by omega)]
          exact tracesStem i positive (by omega)

end Jones.OverlapPartition
