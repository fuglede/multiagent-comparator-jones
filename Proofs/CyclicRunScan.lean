import Std

/-! A linear scan for the longest cyclic run of letters satisfying a predicate. -/

namespace Jones.CyclicRunBound

private def runLengths (accept : α → Bool) : List α → Nat × Nat
  | [] => (0, 0)
  | a :: rest =>
    let (leading, longest) := runLengths accept rest
    if accept a then (leading + 1, max (leading + 1) longest) else (0, longest)

private theorem runLengths_leading (accept : α → Bool) (word : List α) :
    (runLengths accept word).1 = (word.takeWhile accept).length := by
  induction word with
  | nil => rfl
  | cons a rest ih => cases h : accept a <;> simp [runLengths,h,ih]

private theorem runLengths_longest_le (accept : α → Bool) (word : List α) (limit : Nat) :
    (runLengths accept word).2 ≤ limit ↔
      ∀ k < word.length, ((word.drop k).takeWhile accept).length ≤ limit := by
  induction word with
  | nil => simp [runLengths]
  | cons a rest ih =>
    have split : (∀ k < (a :: rest).length, (((a :: rest).drop k).takeWhile accept).length ≤ limit) ↔
        ((a :: rest).takeWhile accept).length ≤ limit ∧
          ∀ k < rest.length, ((rest.drop k).takeWhile accept).length ≤ limit := by
      constructor
      · intro all
        exact ⟨all 0 (by simp),fun k hk => all (k+1) (by simpa using hk)⟩
      · intro ⟨head,tail⟩ k hk
        cases k with
        | zero => exact head
        | succ k => exact tail k (by simpa using hk)
    rw [split,← ih]
    cases h : accept a <;> simp [runLengths,h,runLengths_leading,Nat.max_le]

/-- Compute the longest cyclic run by scanning two copies of the word. -/
def cyclicRunLength (accept : α → Bool) (word : List α) : Nat :=
  min word.length (runLengths accept (word ++ word)).2

private theorem rotation_eq_take (word : List α) {k : Nat} (within : k ≤ word.length) :
    (word.drop k ++ word.take k) = ((word ++ word).drop k).take word.length := by
  rw [List.drop_append_of_le_length within,List.take_append,List.length_drop]
  rw [List.take_of_length_le (l := word.drop k) (i := word.length) (by simp),
    show word.length-(word.length-k) = k by omega]

private theorem takeWhile_take (accept : α → Bool) (word : List α) (size : Nat) :
    (word.take size).takeWhile accept = (word.takeWhile accept).take size := by
  induction word generalizing size with
  | nil => simp
  | cons a rest ih => cases size <;> cases h : accept a <;> simp [h,ih]

theorem cyclicRunLength_le_iff (accept : α → Bool) (word : List α) (limit : Nat) :
    cyclicRunLength accept word ≤ limit ↔
      ∀ k ∈ List.range word.length, ((word.drop k ++ word.take k).takeWhile accept).length ≤ limit := by
  have rotated {k : Nat} (within : k < word.length) :
      ((word.drop k ++ word.take k).takeWhile accept).length =
        min word.length ((((word ++ word).drop k).takeWhile accept).length) := by
    rw [rotation_eq_take word (by omega),takeWhile_take,List.length_take]
  by_cases short : word.length ≤ limit
  · refine ⟨fun _ k member => ?_,fun _ => Nat.le_trans (Nat.min_le_left ..) short⟩
    rw [rotated (List.mem_range.mp member)]
    exact Nat.le_trans (Nat.min_le_left ..) short
  · unfold cyclicRunLength
    rw [Std.min_le,or_iff_right short,runLengths_longest_le]
    constructor
    · intro linear k member
      have within := List.mem_range.mp member
      rw [rotated within]
      exact Nat.le_trans (Nat.min_le_right ..) (linear k (by simp; omega))
    · intro cyclic k within
      have bounded (i : Nat) (inside : i < word.length) :
          ((((word ++ word).drop i).takeWhile accept).length) ≤ limit := by
        have fit := cyclic i (List.mem_range.mpr inside)
        rw [rotated inside,Std.min_le,or_iff_right short] at fit
        exact fit
      by_cases first : k < word.length
      · exact bounded k first
      · have tail : k-word.length < word.length := by simp at within; omega
        have fit := bounded (k-word.length) tail
        rw [List.drop_append_of_le_length (Nat.le_of_lt tail)] at fit
        rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_not_gt first), List.nil_append]
        have shorter : ((word.drop (k-word.length)).takeWhile accept).length ≤
            ((word.drop (k-word.length) ++ word).takeWhile accept).length := by
          rw [List.takeWhile_append]
          split
          · simp only [List.length_append]
            omega
          · exact Nat.le_refl _
        exact Nat.le_trans shorter fit

end Jones.CyclicRunBound
