import Std

/-! A cyclic pigeonhole bound for a list of Boolean letters. -/

namespace Jones.CyclicRunBound

private def leadingFalse (trace : List Bool) : Nat := (trace.takeWhile (! ·)).length

private theorem leadingFalse_append (left right : List Bool) :
    leadingFalse left ≤ leadingFalse (left ++ right) := by
  unfold leadingFalse
  rw [List.takeWhile_append]
  split <;> simp_all

private theorem linear_bound (trace : List Bool) (limit : Nat)
    (bounds : ∀ front back, trace = front ++ back → leadingFalse back ≤ limit) :
    trace.count false ≤ leadingFalse trace + trace.count true * limit := by
  induction trace with
  | nil => simp [leadingFalse]
  | cons bit rest ih =>
    have tailBounds (front back : List Bool) (split : rest = front ++ back) :
        leadingFalse back ≤ limit := bounds (bit :: front) back (congrArg (bit :: ·) split)
    have tail := ih tailBounds
    cases bit with
    | false =>
      simp [leadingFalse] at tail ⊢
      omega
    | true =>
      have leading := bounds [true] rest rfl
      simp [leadingFalse,Nat.add_mul] at leading tail ⊢
      omega

private theorem rotation_bound (before after : List Bool) (limit : Nat)
    (bounds : ∀ front back, before ++ after = front ++ back → leadingFalse (back ++ front) ≤ limit)
    (front back : List Bool) (split : after ++ before = front ++ back) :
    leadingFalse (back ++ front) ≤ limit := by
  rcases List.append_eq_append_iff.mp split with ⟨mid,rfl,remainder⟩ | ⟨mid,head,rfl⟩
  · have fit := bounds mid (back ++ after) (by simp [remainder,List.append_assoc])
    simpa only [List.append_assoc] using fit
  · have fit := bounds (before ++ front) mid (by simp [head,List.append_assoc])
    simpa only [List.append_assoc] using fit

/-- If the separator occurs, a cyclic trace with false runs of length at
most `limit` has at most `limit` false letters per true separator. -/
theorem count_false_le (trace : List Bool) (limit : Nat) (hasSeparator : 0 < trace.count true)
    (bounds : ∀ k ∈ List.range trace.length,
      ((trace.drop k ++ trace.take k).takeWhile (! ·)).length ≤ limit) :
    trace.count false ≤ trace.count true * limit := by
  have separator := List.count_pos_iff.mp hasSeparator
  have allSplits (front back : List Bool) (split : trace = front ++ back) :
      leadingFalse (back ++ front) ≤ limit := by
    cases back with
    | nil =>
      have positive : 0 < trace.length := List.length_pos_of_mem separator
      have atZero := bounds 0 (List.mem_range.mpr positive)
      simpa [leadingFalse,split] using atZero
    | cons bit rest =>
      have inside : front.length ∈ List.range trace.length := by simp [split]
      simpa [leadingFalse,split] using bounds front.length inside
  obtain ⟨before,after,rfl⟩ := List.append_of_mem separator
  have restBounds (front back : List Bool) (split : (true :: after) ++ before = front ++ back) :
      leadingFalse back ≤ limit :=
    Nat.le_trans (leadingFalse_append back front)
      (rotation_bound before (true :: after) limit allSplits front back split)
  have counted := linear_bound ((true :: after) ++ before) limit restBounds
  simpa [leadingFalse,List.count_append,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using counted

theorem sorted_of_all_false_leading (trace : List Bool)
    (covered : trace.count false ≤ (trace.takeWhile (! ·)).length) :
    trace.Pairwise (fun a b => a = false ∨ b = true) := by
  induction trace with
  | nil => simp
  | cons bit rest ih =>
    cases bit with
    | false =>
      have tail : rest.count false ≤ (rest.takeWhile (! ·)).length := by simpa using covered
      exact List.pairwise_cons.mpr ⟨fun _ _ => .inl rfl,ih tail⟩
    | true =>
      have none : rest.count false = 0 := by simpa using covered
      refine List.pairwise_cons.mpr ⟨?_,ih (by simp [none])⟩
      intro bit member
      cases bit with
      | true => exact .inr rfl
      | false =>
        have positive := List.count_pos_iff.mpr member
        omega

end Jones.CyclicRunBound
