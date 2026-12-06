import Proofs.ProjectionOrderSymmetry
import Proofs.CyclicRunBound
import Proofs.CyclicRunScan

/-! Use the first adjacent projection to compare the initial runs of the
leftmost generator before constructing a full five-strand normal order. -/

namespace Jones.AdjacentProjection
open OverlapPartition

private def zeroPrefix (w : List Nat) : Nat := (w.takeWhile (· == 0)).length

private def firstPairPrefix : List Nat → Nat
  | [] => 0
  | 0 :: w => firstPairPrefix w + 1
  | 1 :: _ => 0
  | (_+2) :: w => firstPairPrefix w

private theorem prefix_eq_trace (w : List Nat) :
    firstPairPrefix w = ((unsignedAdjacentTrace 1 w).takeWhile (! ·)).length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    match i with
    | 0 => simp [firstPairPrefix, unsignedAdjacentTrace, ih]
    | 1 => simp [firstPairPrefix, unsignedAdjacentTrace]
    | j+2 =>
      simp only [firstPairPrefix, unsignedAdjacentTrace, List.filterMap_cons] at *
      rw [ite_eq_right (show j+2 ≠ 1 by omega),
        ite_eq_right (show j+2+1 ≠ 1 by omega)]
      exact ih

private theorem zeroPrefix_replicate_succ (n k : Nat) :
    zeroPrefix (List.replicate n (k+1)) = 0 := by
  cases n <;> simp [zeroPrefix, List.replicate_succ]

private theorem prefix_extend_high (k : Nat) (positive : 0 < k) (w : List Nat)
    (trace : List Bool) : zeroPrefix (extendTrace k w trace) = zeroPrefix w := by
  induction w generalizing trace with
  | nil => exact zeroPrefix_replicate_succ _ _
  | cons i w ih =>
    by_cases same : i = k
    · subst i
      unfold extendTrace
      rw [ite_eq_left rfl]
      have nonzero : k ≠ 0 := by omega
      cases ((trace.takeWhile id).length) with
      | zero => simp [zeroPrefix, nonzero]
      | succ count => simp [zeroPrefix, List.replicate_succ, nonzero]
    · rw [extendTrace, ite_eq_right same]
      by_cases zero : i = 0
      · subst i
        exact congrArg (· + 1) (ih trace)
      · simp [zeroPrefix, zero]

private theorem trace_count_false (w : List Nat) :
    (unsignedAdjacentTrace 1 w).count false = w.count 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [show unsignedAdjacentTrace 1 (i :: w) =
        if i = 1 then true :: unsignedAdjacentTrace 1 w
        else if i+1 = 1 then false :: unsignedAdjacentTrace 1 w
        else unsignedAdjacentTrace 1 w by
          unfold unsignedAdjacentTrace
          rw [List.filterMap_cons]
          by_cases hi : i = 1 <;> by_cases hj : i+1 = 1 <;>
            simp only [hi, hj, ite_true, ite_false]]
    match i with
    | 0 => simp only [Nat.zero_ne_one, ite_false, ite_true, List.count_cons_self, ih]
    | 1 => simp [ih]
    | j+2 => simp [ih, show j+2 ≠ 1 by omega]

private theorem prefix_extend_zero (trace : List Bool) :
    zeroPrefix (extendTrace 0 (List.replicate (trace.count false) 0) trace) =
      (trace.takeWhile (! ·)).length := by
  induction trace with
  | nil => rfl
  | cons b trace ih =>
    cases b
    · simp only [List.count_cons_self, List.replicate_succ, extendTrace, ite_true,
        List.takeWhile_cons, id_eq, Bool.false_eq_true, ite_false, List.length_nil,
        List.replicate_zero, List.nil_append, List.dropWhile_cons, List.drop_succ_cons,
        List.drop_zero, zeroPrefix, beq_self_eq_true, Bool.not_false, List.length_cons] at *
      exact congrArg Nat.succ ih
    · have step : (true :: trace).count false = trace.count false := by simp
      rw [step]
      cases n : trace.count false with
      | zero =>
        change zeroPrefix (List.replicate ((true :: trace).count true) 1) = 0
        exact zeroPrefix_replicate_succ _ _
      | succ n =>
        simp [List.replicate_succ, extendTrace, zeroPrefix]

/-- On five strands the normal order is obtained by inserting the three adjacent projections. -/
theorem normalOrderFour_eq_extendTrace (w : List Nat) : normalOrder 4 w =
    extendTrace 2 (extendTrace 1 (extendTrace 0 (List.replicate (w.count 0) 0)
      (unsignedAdjacentTrace 1 w)) (unsignedAdjacentTrace 2 w)) (unsignedAdjacentTrace 3 w) :=
  rfl

-- Inserting generators two and three cannot interrupt the initial zero run.
private theorem prefix_normal_four (w : List Nat) :
    zeroPrefix (normalOrder 4 w) = firstPairPrefix w := by
  rw [normalOrderFour_eq_extendTrace, prefix_extend_high 2 (by decide), prefix_extend_high 1 (by decide),
    ← trace_count_false w, prefix_extend_zero, prefix_eq_trace]

private theorem fold_code (n a : Nat) (w : List Nat) :
    w.foldl (fun c i => n*c+i) a = a * n ^ w.length + orderCode n w := by
  induction w generalizing a with
  | nil => simp [orderCode]
  | cons i w ih =>
    simp only [List.foldl_cons, List.length_cons, orderCode, Nat.mul_zero, Nat.zero_add]
    rw [ih (n*a+i), ih i, Nat.pow_succ, Nat.add_mul]
    ac_rfl

private theorem code_cons (n a : Nat) (w : List Nat) :
    orderCode n (a :: w) = a * n ^ w.length + orderCode n w := by
  simpa only [orderCode, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using fold_code n a w

private theorem code_lt_pow (n : Nat) (w : List Nat) (bound : ∀ a ∈ w, a < n) :
    orderCode n w < n ^ w.length := by
  induction w with
  | nil => simp [orderCode]
  | cons a w ih =>
    have head := bound a List.mem_cons_self
    have tail := ih (fun b member => bound b (List.mem_cons_of_mem _ member))
    rw [code_cons, List.length_cons, Nat.pow_succ]
    calc
      _ < a * n ^ w.length + n ^ w.length := Nat.add_lt_add_left tail _
      _ = (a+1) * n ^ w.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n ^ w.length * n := by
        rw [Nat.mul_comm (n ^ w.length) n]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt head)

-- Among bounded digits in equal-length words, a longer zero run wins the comparison.
private theorem code_lt_of_prefix (n : Nat) (u v : List Nat) (size : u.length = v.length)
    (within : ∀ a ∈ u, a < n) (longer : zeroPrefix v < zeroPrefix u) :
    orderCode n u < orderCode n v := by
  induction u generalizing v with
  | nil => simp [zeroPrefix] at longer
  | cons a u ih =>
    cases v with
    | nil => simp at size
    | cons b v =>
      have az : a = 0 := by
        by_cases h : a = 0
        · exact h
        · simp [zeroPrefix, h] at longer
      subst a
      have uSize : u.length = v.length := by simpa using size
      have uWithin : ∀ a ∈ u, a < n := fun a hm => within a (List.mem_cons_of_mem _ hm)
      rw [code_cons, code_cons, Nat.zero_mul, Nat.zero_add]
      by_cases bz : b = 0
      · subst b
        simp only [Nat.zero_mul, Nat.zero_add]
        apply ih v uSize uWithin
        simpa [zeroPrefix, List.takeWhile_cons] using longer
      · have tail := code_lt_pow n u uWithin
        rw [uSize] at tail
        exact Nat.lt_of_lt_of_le tail
          (Nat.le_trans (by have h := Nat.mul_le_mul_right (n ^ v.length) (show 1 ≤ b by omega)
                            simpa using h) (Nat.le_add_right ..))

private theorem normal_length_four (w : List Nat) (within : ∀ a ∈ w, a < 4) :
    (normalOrder 4 w).length = w.length := by
  let positive : BraidWord 4 := (decodeIndices 4 w).map fun i => ⟨i, .positive⟩
  have unsignedEq : unsigned positive = w := by
    simpa only [positive, unsigned, List.map_map, Function.comp_def] using val_decodeIndices 4 w within
  obtain ⟨v, indices, perm, _⟩ := normalOrder_lift positive
  have sameLength : (unsigned v).length = (unsigned positive).length := by
    simpa only [unsigned, List.length_map] using perm.length_eq
  simpa only [indices, unsignedEq] using sameLength

private def compareFour (base target : List Nat) : Bool :=
  if zeroPrefix base < firstPairPrefix target then false
  else if firstPairPrefix target < zeroPrefix base then true
  else decide (orderCode 4 base ≤ orderCode 4 (normalOrder 4 target))

private theorem compareFour_eq (base target : List Nat) (length : base.length = target.length)
    (baseWithin : ∀ i ∈ base, i < 4) (targetWithin : ∀ i ∈ target, i < 4) :
    compareFour base target = decide (orderCode 4 base ≤ orderCode 4 (normalOrder 4 target)) := by
  have size := normal_length_four target targetWithin
  have normWithin := (normalOrder_realizes 4 target targetWithin).1
  unfold compareFour
  split
  next greater =>
    have inequality : orderCode 4 (normalOrder 4 target) < orderCode 4 base := by
      apply code_lt_of_prefix 4 _ _ (size.trans length.symm) normWithin
      rwa [prefix_normal_four]
    exact (decide_eq_false (Nat.not_le_of_lt inequality)).symm
  next _ =>
    split
    next less =>
      have inequality : orderCode 4 base < orderCode 4 (normalOrder 4 target) := by
        apply code_lt_of_prefix 4 _ _ (length.trans size.symm) baseWithin
        rwa [prefix_normal_four]
      exact (decide_eq_true (Nat.le_of_lt inequality)).symm
    next _ => rfl

private def cycleOrderFour (base other : List Nat) : Bool :=
  (List.range other.length).all fun k => compareFour base (other.drop k ++ other.take k)

private theorem cycleOrderFour_false_of_zero_later (w : List Nat) (empty : zeroPrefix w = 0)
    (zero : 0 ∈ w) : cycleOrderFour w w = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨front, back, rfl⟩ := List.append_of_mem zero
  have cut : front.length ∈ List.range (front ++ 0 :: back).length := by simp
  have rotated := List.all_eq_true.mp accepted front.length cut
  simp [compareFour, firstPairPrefix, empty] at rotated

private theorem cycleOrderFour_eq (base other : List Nat) (length : base.length = other.length)
    (baseWithin : ∀ i ∈ base, i < 4) (otherWithin : ∀ i ∈ other, i < 4) :
    cycleOrderFour base other = (List.range other.length).all (fun k =>
      decide (orderCode 4 base ≤ orderCode 4 (normalOrder 4 (other.drop k ++ other.take k)))) := by
  unfold cycleOrderFour
  apply congrArg (List.all (List.range other.length))
  funext k
  refine compareFour_eq _ _ ?_ baseWithin ?_
  · simp only [List.length_append, List.length_drop, List.length_take]
    omega
  · intro i member
    rcases List.mem_append.mp member with drop | take
    · exact otherWithin i (List.mem_of_mem_drop drop)
    · exact otherWithin i (List.mem_of_mem_take take)

/-- Compare leading zero runs before normalizing the entire rotated word. -/
def symmetryMinimumFour (w : List Nat) : Bool :=
  if zeroPrefix w = 0 ∧ 0 ∈ w then false
  else cycleOrderFour w w && cycleOrderFour w (w.map fun i => 4 - (i+1))

/-- A word that uses generator zero must start there to be symmetry-minimal. -/
theorem symmetryMinimumFour_false_of_head_ne_zero (w : List Nat)
    (head : w.head? ≠ some 0) (zero : 0 ∈ w) : symmetryMinimumFour w = false := by
  have empty : zeroPrefix w = 0 := by
    cases w with
    | nil => rfl
    | cons i w => simp [zeroPrefix, show i ≠ 0 from fun eq => head (by simp [eq])]
  simp [symmetryMinimumFour, empty, zero]

theorem symmetryMinimumFour_eq (w : List Nat) (bounded : ∀ i ∈ w, i < 4) :
    symmetryMinimumFour w = symmetryMinimum 4 w := by
  have reflected : ∀ i ∈ w.map (fun j => 4 - (j+1)), i < 4 := by
    intro i member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    omega
  have remaining : (cycleOrderFour w w && cycleOrderFour w (w.map fun i => 4 - (i+1))) =
      symmetryMinimum 4 w := by
    rw [cycleOrderFour_eq w w rfl bounded bounded,
      cycleOrderFour_eq w _ (by simp) bounded reflected]
    rfl
  unfold symmetryMinimumFour
  split
  next rejected =>
    rw [← remaining, cycleOrderFour_false_of_zero_later w rejected.1 rejected.2]
    rfl
  next _ => exact remaining

/-- Compare the leading zero run before normalizing a reversed rotation. -/
def reversalMinimumFour (w : List Nat) : Bool :=
  cycleOrderFour w w.reverse && cycleOrderFour w (w.reverse.map fun i => 4 - (i+1))

theorem reversalMinimumFour_eq (w : List Nat) (bounded : ∀ i ∈ w, i < 4) :
    reversalMinimumFour w = reversalMinimum 4 w := by
  have reversed : ∀ i ∈ w.reverse, i < 4 := fun i member => bounded i (List.mem_reverse.mp member)
  have reflected : ∀ i ∈ w.reverse.map (fun j => 4 - (j+1)), i < 4 := by
    intro i member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    omega
  unfold reversalMinimumFour
  rw [cycleOrderFour_eq w w.reverse (by simp) bounded reversed,
    cycleOrderFour_eq w _ (by simp) bounded reflected]
  rfl

private theorem reflected_first_trace (w : List Nat) (bounded : ∀ i ∈ w, i < 4) :
    unsignedAdjacentTrace 1 (w.map fun i => 4 - (i+1)) =
      (unsignedAdjacentTrace 3 w).map (! ·) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have small := bounded i List.mem_cons_self
    have tail := ih (fun j member => bounded j (List.mem_cons_of_mem _ member))
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> simpa [unsignedAdjacentTrace] using tail

private theorem takeWhile_map_not_length (trace : List Bool) :
    (((trace.map (! ·)).takeWhile (! ·))).length = (trace.takeWhile id).length := by
  induction trace with
  | nil => rfl
  | cons bit trace ih => cases bit <;> simp [ih]

private theorem rotatedTracePrefix_le_of_rotationBounds {base r : List Nat} {trace : List Bool}
    (traceEq : unsignedAdjacentTrace 1 r = trace)
    (bounds : ∀ k ∈ List.range r.length, firstPairPrefix (r.drop k ++ r.take k) ≤ zeroPrefix base)
    {cut : Nat} (member : cut ∈ List.range trace.length) :
    ((trace.drop cut ++ trace.take cut).takeWhile (! ·)).length ≤ zeroPrefix base := by
  have cutBound : cut < trace.length := List.mem_range.mp member
  let project (i : Nat) : Option Bool :=
    if i = 1 then some true else if i+1 = 1 then some false else none
  have splitTrace : r.filterMap project = trace.take cut ++ trace.drop cut := by
    change unsignedAdjacentTrace 1 r = _
    rw [traceEq, List.take_append_drop]
  obtain ⟨stem, suffix, splitWord, stemTrace, suffixTrace⟩ :=
    List.filterMap_eq_append_iff.mp splitTrace
  have suffixLength := List.length_filterMap_le project suffix
  rw [suffixTrace, List.length_drop] at suffixLength
  have cutMember : stem.length ∈ List.range r.length := by
    rw [List.mem_range, splitWord, List.length_append]
    omega
  have rotated : r.drop stem.length ++ r.take stem.length = suffix ++ stem := by
    simp [splitWord]
  have fit : firstPairPrefix (suffix ++ stem) ≤ zeroPrefix base := rotated ▸ bounds stem.length cutMember
  have rotatedTrace : unsignedAdjacentTrace 1 (suffix ++ stem) = trace.drop cut ++ trace.take cut := by
    change (suffix ++ stem).filterMap project = _
    rw [List.filterMap_append, suffixTrace, stemTrace]
  rwa [prefix_eq_trace, rotatedTrace] at fit

private theorem rotatedTracePrefix_le {base r : List Nat} {trace : List Bool}
    (traceEq : unsignedAdjacentTrace 1 r = trace) (cycle : cycleOrderFour base r = true)
    {cut : Nat} (member : cut ∈ List.range trace.length) :
    ((trace.drop cut ++ trace.take cut).takeWhile (! ·)).length ≤ zeroPrefix base := by
  apply rotatedTracePrefix_le_of_rotationBounds traceEq ?_ member
  intro k hk
  have comparison := List.all_eq_true.mp cycle k hk
  apply Nat.le_of_not_gt
  intro tooLong
  simp [compareFour,tooLong] at comparison

/-- No reflected rotation can put a longer run of generator zero first. -/
def reflectedRunsFit (first last : List Bool) : Bool :=
  decide (CyclicRunBound.cyclicRunLength id last ≤ (first.takeWhile (! ·)).length)

private theorem reflectedRunsFit_iff (first last : List Bool) :
    reflectedRunsFit first last = true ↔ ∀ cut ∈ List.range last.length,
      ((last.drop cut ++ last.take cut).takeWhile id).length ≤ (first.takeWhile (! ·)).length := by
  rw [reflectedRunsFit,decide_eq_true_eq,CyclicRunBound.cyclicRunLength_le_iff]

theorem reflectedRunsFit_of_symmetryMinimumFour (w : List Nat)
    (bounded : ∀ i ∈ w, i < 4) (normal : normalOrder 4 w = w)
    (accepted : symmetryMinimumFour w = true) :
    reflectedRunsFit (unsignedAdjacentTrace 1 w) (unsignedAdjacentTrace 3 w) = true := by
  let r := w.map fun i => 4 - (i+1)
  let last := unsignedAdjacentTrace 3 w
  have traceEq : unsignedAdjacentTrace 1 r = last.map (! ·) := reflected_first_trace w bounded
  have cycle : cycleOrderFour w r = true := by
    unfold symmetryMinimumFour at accepted
    split at accepted
    · contradiction
    · exact (Bool.and_eq_true_iff.mp accepted).2
  have leading : zeroPrefix w = ((unsignedAdjacentTrace 1 w).takeWhile (! ·)).length := by
    calc
      _ = zeroPrefix (normalOrder 4 w) := congrArg zeroPrefix normal.symm
      _ = _ := (prefix_normal_four w).trans (prefix_eq_trace w)
  apply (reflectedRunsFit_iff _ _).mpr
  intro cut member
  have fit := rotatedTracePrefix_le traceEq cycle (by simpa using member)
  rw [← List.map_drop, ← List.map_take, ← List.map_append, takeWhile_map_not_length, leading] at fit
  exact fit

private theorem zeroPrefix_le_firstPairPrefix (w : List Nat) : zeroPrefix w ≤ firstPairPrefix w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons i w ih =>
    cases i with
    | zero =>
      simpa [zeroPrefix, firstPairPrefix] using Nat.add_le_add_right ih 1
    | succ i =>
      simp [zeroPrefix]

/-- The leading zero run is maximal among rotations of the first adjacent projection. -/
def initialZeroRunIsMaximal (first : List Bool) : Bool :=
  decide (CyclicRunBound.cyclicRunLength (! ·) first ≤ (first.takeWhile (! ·)).length)

private theorem initialZeroRunIsMaximal_iff (first : List Bool) :
    initialZeroRunIsMaximal first = true ↔ ∀ cut ∈ List.range first.length,
      ((first.drop cut ++ first.take cut).takeWhile (! ·)).length ≤ (first.takeWhile (! ·)).length := by
  rw [initialZeroRunIsMaximal,decide_eq_true_eq,CyclicRunBound.cyclicRunLength_le_iff]

theorem initialZeroRunIsMaximal_of_symmetryMinimumFour (w : List Nat)
    (accepted : symmetryMinimumFour w = true) :
    initialZeroRunIsMaximal (unsignedAdjacentTrace 1 w) = true := by
  have cycle : cycleOrderFour w w = true := by
    unfold symmetryMinimumFour at accepted
    split at accepted
    · contradiction
    · exact (Bool.and_eq_true_iff.mp accepted).1
  have leading : zeroPrefix w ≤ ((unsignedAdjacentTrace 1 w).takeWhile (! ·)).length :=
    (prefix_eq_trace w) ▸ zeroPrefix_le_firstPairPrefix w
  apply (initialZeroRunIsMaximal_iff _).mpr
  intro cut member
  exact Nat.le_trans (rotatedTracePrefix_le rfl cycle member) leading

private theorem prefix_normal_by_width (k : Nat) (w : List Nat) :
    zeroPrefix (normalOrder (k+2) w) = firstPairPrefix w := by
  induction k with
  | zero =>
    rw [normalOrder_add_gap]
    change zeroPrefix (extendTrace 0 (List.replicate (w.count 0) 0) (unsignedAdjacentTrace 1 w)) = _
    rw [← trace_count_false w,prefix_extend_zero,prefix_eq_trace]
  | succ k ih =>
    rw [normalOrder_add_gap,prefix_extend_high (k+1) (by omega),← ih]

private theorem normal_length_bounded (n : Nat) (w : List Nat) (within : ∀ a ∈ w, a < n) :
    (normalOrder n w).length = w.length := by
  let positive : BraidWord n := (decodeIndices n w).map fun i => ⟨i,.positive⟩
  have unsignedEq : unsigned positive = w := by
    simpa only [positive,unsigned,List.map_map,Function.comp_def] using val_decodeIndices n w within
  obtain ⟨v,indices,perm,_⟩ := normalOrder_lift positive
  have sameLength : (unsigned v).length = (unsigned positive).length := by
    simpa only [unsigned,List.length_map] using perm.length_eq
  simpa only [indices,unsignedEq] using sameLength

private def compareByPrefix (n : Nat) (base target : List Nat) : Bool :=
  if zeroPrefix base < firstPairPrefix target then false
  else if firstPairPrefix target < zeroPrefix base then true
  else decide (orderCode n base ≤ orderCode n (normalOrder n target))

private theorem compareByPrefix_eq (n : Nat) (width : 2 ≤ n) (base target : List Nat)
    (length : base.length = target.length) (baseWithin : ∀ i ∈ base, i < n)
    (targetWithin : ∀ i ∈ target, i < n) :
    compareByPrefix n base target = decide (orderCode n base ≤ orderCode n (normalOrder n target)) := by
  have size := normal_length_bounded n target targetWithin
  have normWithin := (normalOrder_realizes n target targetWithin).1
  have leading : zeroPrefix (normalOrder n target) = firstPairPrefix target := by
    rw [show n = (n-2)+2 by omega, prefix_normal_by_width]
  unfold compareByPrefix
  split
  next greater =>
    have inequality : orderCode n (normalOrder n target) < orderCode n base :=
      code_lt_of_prefix n _ _ (size.trans length.symm) normWithin (by rwa [leading])
    exact (decide_eq_false (Nat.not_le_of_lt inequality)).symm
  next _ =>
    split
    next less =>
      have inequality : orderCode n base < orderCode n (normalOrder n target) :=
        code_lt_of_prefix n _ _ (length.trans size.symm) baseWithin (by rwa [leading])
      exact (decide_eq_true (Nat.le_of_lt inequality)).symm
    next _ => rfl

private def suffixPairPrefixes (after : Nat) : List Nat → Nat × List Nat
  | [] => (after, [])
  | i :: rest =>
    let (leading, prefixes) := suffixPairPrefixes after rest
    let here := if i = 0 then leading + 1 else if i = 1 then 0 else leading
    (here, here :: prefixes)

private theorem suffixPairPrefixes_eq (word suffix : List Nat) :
    suffixPairPrefixes (firstPairPrefix suffix) word = (firstPairPrefix (word ++ suffix),
      (List.range word.length).map fun k => firstPairPrefix (word.drop k ++ suffix)) := by
  induction word with
  | nil => simp [suffixPairPrefixes]
  | cons i rest ih =>
    rw [suffixPairPrefixes,ih,List.length_cons,List.range_succ_eq_map]
    rcases i with _ | _ | i <;> simp [firstPairPrefix,List.map_map,Function.comp_def]

private theorem firstPairPrefix_append_of_mem {word : List Nat} (neighbor : 1 ∈ word)
    (rest : List Nat) : firstPairPrefix (word ++ rest) = firstPairPrefix word := by
  induction word with
  | nil => simp at neighbor
  | cons i word ih =>
    rcases i with _ | _ | i <;> simp_all [firstPairPrefix]

private theorem firstPairPrefix_eq_count {word : List Nat} (neighbor : 1 ∉ word) :
    firstPairPrefix word = word.count 0 := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    rcases i with _ | _ | i <;> simp_all [firstPairPrefix,Nat.add_comm]

/-- Compute the leading run in the first projection for each cyclic cut. -/
private def rotationPairPrefixes (w : List Nat) : List Nat :=
  if w.contains 1 then (suffixPairPrefixes (firstPairPrefix w) w).2
  else List.replicate w.length (w.count 0)

private theorem rotationPairPrefixes_eq (w : List Nat) :
    rotationPairPrefixes w = (List.range w.length).map fun k => firstPairPrefix (w.drop k ++ w.take k) := by
  unfold rotationPairPrefixes
  by_cases neighbor : 1 ∈ w
  · rw [ite_eq_left (List.contains_iff_mem.mpr neighbor),suffixPairPrefixes_eq]
    apply List.map_congr_left
    intro k _
    have rotated : 1 ∈ w.drop k ++ w.take k := by
      have member : 1 ∈ w.take k ++ w.drop k := by rwa [List.take_append_drop]
      exact List.mem_append.mpr (List.mem_append.mp member).symm
    calc
      firstPairPrefix (w.drop k ++ w) = firstPairPrefix ((w.drop k ++ w.take k) ++ w.drop k) := by
        rw [List.append_assoc,List.take_append_drop]
      _ = _ := firstPairPrefix_append_of_mem rotated _
  · rw [ite_eq_right (fun found => neighbor (List.contains_iff_mem.mp found)),
      ← show (List.range w.length).map (fun _ => w.count 0) = List.replicate w.length (w.count 0) by
        rw [List.map_const',List.length_range]]
    apply List.map_congr_left
    intro k _
    have absent : 1 ∉ w.drop k ++ w.take k := by
      intro found
      rcases List.mem_append.mp found with h | h
      · exact neighbor (List.mem_of_mem_drop h)
      · exact neighbor (List.mem_of_mem_take h)
    rw [firstPairPrefix_eq_count absent,List.count_append,Nat.add_comm,← List.count_append,List.take_append_drop]

private def cycleOrderByPrefix (n : Nat) (base other : List Nat) : Bool :=
  let leading := zeroPrefix base
  let code := orderCode n base
  (rotationPairPrefixes other).zipIdx.all fun (targetLeading,k) =>
    if leading < targetLeading then false
    else if targetLeading < leading then true
    else decide (code ≤ orderCode n (normalOrder n (other.drop k ++ other.take k)))

private theorem cycleOrderByPrefix_eq_all (n : Nat) (base other : List Nat) :
    cycleOrderByPrefix n base other =
      (List.range other.length).all (fun k => compareByPrefix n base (other.drop k ++ other.take k)) := by
  unfold cycleOrderByPrefix
  rw [rotationPairPrefixes_eq,List.zipIdx_map,List.all_map,List.zipIdx_eq_zip_range',List.length_range,
    ← List.range_eq_range',List.zip_eq_zipWith,List.zipWith_self,List.all_map]
  rfl

private theorem cycleOrderByPrefix_eq (n : Nat) (width : 2 ≤ n) (base other : List Nat)
    (length : base.length = other.length) (baseWithin : ∀ i ∈ base, i < n)
    (otherWithin : ∀ i ∈ other, i < n) :
    cycleOrderByPrefix n base other = (List.range other.length).all (fun k =>
      decide (orderCode n base ≤ orderCode n (normalOrder n (other.drop k ++ other.take k)))) := by
  rw [cycleOrderByPrefix_eq_all]
  apply congrArg (List.all (List.range other.length))
  funext k
  refine compareByPrefix_eq n width _ _ ?_ baseWithin ?_
  · simp only [List.length_append,List.length_drop,List.length_take]
    omega
  · intro i member
    rcases List.mem_append.mp member with drop | take
    · exact otherWithin i (List.mem_of_mem_drop drop)
    · exact otherWithin i (List.mem_of_mem_take take)

/-- Compare normalized rotations at any width, using the initial zero run
to decide when normalizing a rotation is unnecessary. -/
def symmetryMinimumByPrefix (n : Nat) (w : List Nat) : Bool :=
  if 2 ≤ n then cycleOrderByPrefix n w w && cycleOrderByPrefix n w (w.map fun i => n - (i+1))
  else symmetryMinimum n w

theorem symmetryMinimumByPrefix_eq (n : Nat) (w : List Nat) (bounded : ∀ i ∈ w, i < n) :
    symmetryMinimumByPrefix n w = symmetryMinimum n w := by
  unfold symmetryMinimumByPrefix
  split
  next width =>
    have reflected : ∀ i ∈ w.map (fun j => n - (j+1)), i < n := by
      intro i member
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
      omega
    rw [cycleOrderByPrefix_eq n width w w rfl bounded bounded,
      cycleOrderByPrefix_eq n width w _ (by simp) bounded reflected]
    rfl
  next _ => rfl

/-- The same leading-run comparison for reversed rotations. -/
def reversalMinimumByPrefix (n : Nat) (w : List Nat) : Bool :=
  if 2 ≤ n then cycleOrderByPrefix n w w.reverse &&
    cycleOrderByPrefix n w (w.reverse.map fun i => n - (i+1))
  else reversalMinimum n w

theorem reversalMinimumByPrefix_eq (n : Nat) (w : List Nat) (bounded : ∀ i ∈ w, i < n) :
    reversalMinimumByPrefix n w = reversalMinimum n w := by
  unfold reversalMinimumByPrefix
  split
  next width =>
    have reversed : ∀ i ∈ w.reverse, i < n := fun i member => bounded i (List.mem_reverse.mp member)
    have reflected : ∀ i ∈ w.reverse.map (fun j => n - (j+1)), i < n := by
      intro i member
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
      omega
    rw [cycleOrderByPrefix_eq n width w w.reverse (by simp) bounded reversed,
      cycleOrderByPrefix_eq n width w _ (by simp) bounded reflected]
    rfl
  next _ => rfl

private theorem rotationBounds_of_cycleOrderByPrefix (n : Nat) (base other : List Nat)
    (cycles : cycleOrderByPrefix n base other = true) :
    ∀ k ∈ List.range other.length, firstPairPrefix (other.drop k ++ other.take k) ≤ zeroPrefix base := by
  intro k member
  rw [cycleOrderByPrefix_eq_all] at cycles
  have comparison := List.all_eq_true.mp cycles k member
  apply Nat.le_of_not_gt
  intro tooLong
  simp [compareByPrefix,tooLong] at comparison

theorem firstTraceHasMaximalRun_of_symmetryMinimumByPrefix (n : Nat) (width : 2 ≤ n)
    (w : List Nat) (accepted : symmetryMinimumByPrefix n w = true) :
    initialZeroRunIsMaximal (unsignedAdjacentTrace 1 w) = true := by
  have cycles : cycleOrderByPrefix n w w = true := by
    simp only [symmetryMinimumByPrefix,ite_eq_left width,Bool.and_eq_true] at accepted
    exact accepted.1
  have fits := rotationBounds_of_cycleOrderByPrefix n w w cycles
  have leading : zeroPrefix w ≤ ((unsignedAdjacentTrace 1 w).takeWhile (! ·)).length :=
    (prefix_eq_trace w) ▸ zeroPrefix_le_firstPairPrefix w
  apply (initialZeroRunIsMaximal_iff _).mpr
  intro k member
  exact Nat.le_trans (rotatedTracePrefix_le_of_rotationBounds rfl fits member) leading

private theorem reflected_first_trace_at_width (n : Nat) (width : 2 ≤ n) (w : List Nat)
    (bounded : ∀ i ∈ w, i < n) :
    unsignedAdjacentTrace 1 (w.map fun i => n - (i+1)) =
      (unsignedAdjacentTrace (n-1) w).map (! ·) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have small := bounded i List.mem_cons_self
    have tail := ih (fun j member => bounded j (List.mem_cons_of_mem _ member))
    simp only [unsignedAdjacentTrace, List.map_cons, List.filterMap_cons] at tail ⊢
    by_cases right : i = n-1
    · have lo : n-(i+1) = 0 := by omega
      rw [lo]
      simpa [right] using congrArg (List.cons false) tail
    · by_cases near : i+1 = n-1
      · have hi : n-(i+1) = 1 := by omega
        rw [hi]
        simpa [right,near] using congrArg (List.cons true) tail
      · have hi : n-(i+1) ≠ 1 := by omega
        have lo : n-(i+1) ≠ 0 := by omega
        simpa [right,near,hi,lo] using tail

/-- Every cyclic run of the rightmost gap is bounded by the leading zero run
in the first projection of a symmetry-minimal word. -/
theorem reflectedRunsFit_of_symmetryMinimumAtWidth (n : Nat) (width : 2 ≤ n)
    (w : List Nat) (bounded : ∀ i ∈ w, i < n) (accepted : symmetryMinimum n w = true) :
    reflectedRunsFit (unsignedAdjacentTrace 1 w) (unsignedAdjacentTrace (n-1) w) = true := by
  let r := w.map fun i => n - (i+1)
  let last := unsignedAdjacentTrace (n-1) w
  have traceEq : unsignedAdjacentTrace 1 r = last.map (! ·) :=
    reflected_first_trace_at_width n width w bounded
  have fast := (symmetryMinimumByPrefix_eq n w bounded).trans accepted
  have cycles : cycleOrderByPrefix n w r = true := by
    simp only [symmetryMinimumByPrefix,ite_eq_left width,Bool.and_eq_true] at fast
    exact fast.2
  have leading : zeroPrefix w ≤ ((unsignedAdjacentTrace 1 w).takeWhile (! ·)).length :=
    (prefix_eq_trace w) ▸ zeroPrefix_le_firstPairPrefix w
  apply (reflectedRunsFit_iff _ _).mpr
  intro cut member
  have fit := rotatedTracePrefix_le_of_rotationBounds traceEq
    (rotationBounds_of_cycleOrderByPrefix n w r cycles) (by simpa using member)
  rw [← List.map_drop, ← List.map_take, ← List.map_append, takeWhile_map_not_length] at fit
  exact Nat.le_trans fit leading

private theorem count_reflected (n target : Nat) (w : List Nat) (within : target < n)
    (bounded : ∀ i ∈ w, i < n) :
    (w.map (fun i => n - (i+1))).count target = w.count (n - (target+1)) := by
  rw [List.count_eq_countP,List.countP_map,List.count_eq_countP]
  apply List.countP_congr
  intro i member
  have inside := bounded i member
  simp only [Function.comp_def,beq_iff_eq]
  omega

/-- In the reflected projection, each occurrence of the neighboring gap
can separate at most one run of the rightmost gap. Symmetry minimality
bounds those cyclic runs by the leading zero run of the original word. -/
theorem reflectionCountBound_of_symmetryMinimum (n : Nat) (width : 2 ≤ n) (w : List Nat)
    (bounded : ∀ i ∈ w, i < n) (neighbor : 0 < w.count (n-2))
    (accepted : symmetryMinimum n w = true) :
    w.count (n-1) ≤ w.count (n-2) * (w.takeWhile (· == 0)).length := by
  let reflected := w.map fun i => n - (i+1)
  have fast := (symmetryMinimumByPrefix_eq n w bounded).trans accepted
  have cycles : cycleOrderByPrefix n w reflected = true := by
    simp only [symmetryMinimumByPrefix,ite_eq_left width,Bool.and_eq_true] at fast
    exact fast.2
  have low : (unsignedAdjacentTrace 1 reflected).count false = w.count (n-1) := by
    rw [(adjacentTrace_counts 0 reflected).1]
    exact count_reflected n 0 w (by omega) bounded
  have high : (unsignedAdjacentTrace 1 reflected).count true = w.count (n-2) := by
    rw [(adjacentTrace_counts 0 reflected).2]
    exact count_reflected n 1 w (by omega) bounded
  have fits := rotationBounds_of_cycleOrderByPrefix n w reflected cycles
  have cyclic := CyclicRunBound.count_false_le (unsignedAdjacentTrace 1 reflected) (zeroPrefix w)
    (high.symm ▸ neighbor) (fun _ member => rotatedTracePrefix_le_of_rotationBounds rfl fits member)
  simpa only [low,high,zeroPrefix] using cyclic

/-- If the first projection is unsorted, at least one zero lies outside
the initial run of the unsigned word. -/
theorem leadingZeros_lt_of_unsorted_firstTrace (w : List Nat)
    (unsorted : ¬ (unsignedAdjacentTrace 1 w).Pairwise (fun a b => a = false ∨ b = true)) :
    (w.takeWhile (· == 0)).length < w.count 0 := by
  apply Nat.lt_of_not_ge
  intro allLeading
  apply unsorted
  apply CyclicRunBound.sorted_of_all_false_leading
  rw [(adjacentTrace_counts 0 w).1,← prefix_eq_trace]
  exact Nat.le_trans allLeading (zeroPrefix_le_firstPairPrefix w)

end Jones.AdjacentProjection
