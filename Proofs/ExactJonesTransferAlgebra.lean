import Proofs.ExactJonesEvaluator
import Proofs.MatchingLaurentEvaluation

/-! Preservation of Laurent weights by the hash-map matching transfer. -/

namespace Jones.ExactEvaluator

open SparseLaurent Std Lean.Grind
open scoped Std.HashMap
open BoundaryMatchingTransfer (evaluate_timesLoopPower)

/-- Evaluate the accumulated weights with a continuation value for
each matching. -/
def transferValue (a : Rat) (weight : Matching → Rat) (states : Transfer) : Rat :=
  (states.toList.map fun (m,p) => evaluate a p * weight m).sum

private theorem sum_eq_of_perm {ps qs : List Rat} (perm : ps.Perm qs) : ps.sum = qs.sum := by
  induction perm with
  | nil => rfl
  | cons p _ ih => simp only [List.sum_cons,ih]
  | swap p q ps => simp only [List.sum_cons]; rw [← Rat.add_assoc,Rat.add_comm q p,Rat.add_assoc]
  | trans _ _ left right => exact left.trans right

private theorem transferValue_equiv (a : Rat) (weight : Matching → Rat) {states next : Transfer}
    (same : states ~m next) : transferValue a weight states = transferValue a weight next :=
  sum_eq_of_perm (same.toList_perm.map _)

private theorem transferValue_insert (a : Rat) (weight : Matching → Rat) (states : Transfer)
    (m : Matching) (p : Polynomial) :
    transferValue a weight (states.insert m p) = evaluate a p*weight m+transferValue a weight (states.erase m) := by
  let keep (k : Matching) (_ : Polynomial) : Bool := decide (¬(m == k) = true)
  have eraseEq : states.erase m ~m states.filter keep := by
    apply HashMap.Equiv.of_forall_getElem?_eq
    intro k
    rw [HashMap.getElem?_erase,HashMap.getElem?_filter']
    by_cases same : m=k
    · subst k
      cases states[m]? <;> simp [keep,Option.filter]
    · cases states[k]? <;> simp [keep,same,Option.filter]
  have erased := eraseEq.toList_perm.trans (HashMap.toList_filter (m := states) (f := keep))
  have inserted := HashMap.toList_insert_perm (m := states) (k := m) (v := p)
  unfold transferValue
  rw [sum_eq_of_perm (inserted.map _),sum_eq_of_perm (erased.map _)]
  rfl

private theorem transferValue_split (a : Rat) (weight : Matching → Rat) (states : Transfer) (m : Matching) :
    transferValue a weight states = evaluate a (states.getD m [])*weight m+transferValue a weight (states.erase m) := by
  by_cases present : m ∈ states
  · have entry := HashMap.getElem?_eq_some_getD_of_contains (fallback := []) (HashMap.mem_iff_contains.mp present)
    have same : states.insert m (states.getD m []) ~m states := by
      apply HashMap.Equiv.of_forall_getElem?_eq
      intro k
      rw [HashMap.getElem?_insert]
      by_cases eq : m=k
      · subst k
        simp [entry]
      · simp [eq]
    rw [← transferValue_equiv a weight same,transferValue_insert]
  · have same : states.erase m ~m states := by
      apply HashMap.Equiv.of_forall_getElem?_eq
      intro k
      rw [HashMap.getElem?_erase]
      by_cases eq : m=k
      · subst k
        simp [HashMap.getElem?_eq_none present]
      · simp [eq]
    rw [HashMap.getD_eq_fallback present,transferValue_equiv a weight same]
    simp [evaluate,Rat.zero_mul,Rat.zero_add]

/-- Merging a shifted contribution adds its weighted value, including
when cancellation removes the entry. -/
theorem transferValue_addState (a : Rat) (ha : a ≠ 0) (weight : Matching → Rat)
    (states : Transfer) (m : Matching) (p : Polynomial) (shift : Int) :
    transferValue a weight (addState states m p shift) =
      transferValue a weight states+a^shift*evaluate a p*weight m := by
  let merged := addShift (states.getD m []) p shift 1
  have after : transferValue a weight (addState states m p shift) =
      evaluate a merged*weight m+transferValue a weight (states.erase m) := by
    change transferValue a weight (if merged.isEmpty then states.erase m else states.insert m merged) = _
    split
    · rename_i empty
      have zero := List.isEmpty_iff.mp empty
      simp [zero,evaluate,Rat.zero_mul,Rat.zero_add]
    · exact transferValue_insert a weight states m merged
  rw [after,show evaluate a merged = evaluate a (states.getD m [])+(1 : Rat)*a^shift*evaluate a p
    from evaluate_addShift a ha ..,transferValue_split a weight states m]
  grind only

private theorem evaluate_timesLoop (a : Rat) (ha : a ≠ 0) (p : Polynomial) :
    evaluate a (timesLoop p) = TwoPassTrace.loopValue a*evaluate a p := by
  simpa [timesLoopPower,Rat.pow_one] using evaluate_timesLoopPower a ha p 1

/-- Pull back a continuation value through the two smoothing choices. -/
def crossingValue (a : Rat) (c : Crossing gaps) (weight : Matching → Rat) (m : Matching) : Rat :=
  let (cupped,loopClosed) := addCup m (gaps+1) c.index.val
  a^c.sign.exponent*weight m+
    a^(-c.sign.exponent)*(if loopClosed then TwoPassTrace.loopValue a else 1)*weight cupped

private theorem transferValue_entry (a : Rat) (ha : a ≠ 0) (c : Crossing gaps) (weight : Matching → Rat)
    (states : Transfer) (m : Matching) (p : Polynomial) :
    transferValue a weight (transferEntry c states (m,p)) =
      transferValue a weight states+evaluate a p*crossingValue a c weight m := by
  simp only [transferEntry,crossingValue,transferValue_addState a ha]
  cases (addCup m (gaps+1) c.index.val).2 <;>
    simp only [ite_true,ite_false,Bool.false_eq_true,evaluate_timesLoop a ha] <;> grind only

private theorem transferValue_fold (a : Rat) (ha : a ≠ 0) (c : Crossing gaps) (weight : Matching → Rat)
    (entries : List (Matching × Polynomial)) (acc : Transfer) :
    transferValue a weight (entries.foldl (transferEntry c) acc) =
      transferValue a weight acc+(entries.map fun (m,p) => evaluate a p*crossingValue a c weight m).sum := by
  induction entries generalizing acc with
  | nil => simp [Rat.add_zero]
  | cons entry rest ih =>
    obtain ⟨m,p⟩ := entry
    simp only [List.foldl_cons,ih,transferValue_entry a ha,List.map_cons,List.sum_cons,Rat.add_assoc]

/-- A forward crossing transfer preserves the weighted sum under the
corresponding backward continuation. -/
theorem transferValue_crossing (a : Rat) (ha : a ≠ 0) (c : Crossing gaps) (weight : Matching → Rat)
    (states : Transfer) :
    transferValue a weight (transferCrossing states c) = transferValue a (crossingValue a c weight) states := by
  rw [transferCrossing,transferValue_fold a ha]
  have zero : transferValue a weight (∅ : Transfer) = 0 := by simp [transferValue]
  rw [zero,Rat.zero_add]
  rfl

/-- The value of the remaining word for a given current matching. -/
def matchingSuffixValue (a : Rat) : BraidWord gaps → Matching → Rat
  | [] => fun m => TwoPassTrace.loopValue a^(closureCircles m (gaps+1)-1)
  | c::w => crossingValue a c (matchingSuffixValue a w)

private theorem transferValue_word (a : Rat) (ha : a ≠ 0) (w : BraidWord gaps) (states : Transfer) :
    transferValue a (matchingSuffixValue a ([] : BraidWord gaps)) (w.foldl transferCrossing states) =
      transferValue a (matchingSuffixValue a w) states := by
  induction w generalizing states with
  | nil => rfl
  | cons c w ih =>
    rw [List.foldl_cons,ih,transferValue_crossing a ha]
    rfl

private theorem transferValue_initial (a : Rat) (weight : Matching → Rat) (m : Matching) :
    transferValue a weight ((∅ : Transfer).insert m [(0,1)]) = weight m := by
  have inserted := HashMap.toList_insert_perm (m := (∅ : Transfer)) (k := m) (v := [(0,1)])
  unfold transferValue
  rw [sum_eq_of_perm (inserted.map _)]
  simp [evaluate,Rat.zpow_zero,Rat.one_mul,Rat.mul_one,Rat.add_zero]

private theorem evaluate_closeFold (a : Rat) (ha : a ≠ 0) (gaps : Nat)
    (entries : List (Matching × Polynomial)) (acc : Polynomial) :
    evaluate a (entries.foldl (fun s (m,p) => addShift s (timesLoopPower p (closureCircles m (gaps+1)-1)) 0 1) acc) =
      evaluate a acc+(entries.map fun (m,p) => evaluate a p*matchingSuffixValue a ([] : BraidWord gaps) m).sum := by
  induction entries generalizing acc with
  | nil => simp [Rat.add_zero]
  | cons entry rest ih =>
    obtain ⟨m,p⟩ := entry
    simp only [List.foldl_cons,ih,evaluate_addShift a ha,evaluate_timesLoopPower a ha,
      List.map_cons,List.sum_cons,matchingSuffixValue,Rat.intCast_one,Rat.zpow_zero,Rat.one_mul]
    grind only

/-- The executable hash-map transfer has the same value as the backward
smoothing recurrence, with the normalization of the reference state sum. -/
theorem evaluate_fastPolynomial (a : Rat) (ha : a ≠ 0) (b : Braid) :
    evaluate a (fastPolynomial b) = TwoPassTrace.normalize a b.word *
      matchingSuffixValue a b.word (identityMatching (b.gaps+1)) := by
  let start : Transfer := (∅ : Transfer).insert (identityMatching (b.gaps+1)) [(0,1)]
  let states := b.word.foldl transferCrossing start
  let closed := states.toList.foldl (fun acc (m,p) =>
    addShift acc (timesLoopPower p (closureCircles m (b.gaps+1)-1)) 0 1) []
  have bracket : evaluate a closed = matchingSuffixValue a b.word (identityMatching (b.gaps+1)) := by
    change evaluate a (states.toList.foldl (fun acc (m,p) =>
      addShift acc (timesLoopPower p (closureCircles m (b.gaps+1)-1)) 0 1) []) = _
    rw [evaluate_closeFold a ha b.gaps]
    change 0+transferValue a (matchingSuffixValue a ([] : BraidWord b.gaps)) states = _
    rw [Rat.zero_add,show states = b.word.foldl transferCrossing start from rfl,transferValue_word a ha]
    exact transferValue_initial ..
  change evaluate a (addShift [] closed (-3*Khovanov.writhe b.word) (Khovanov.paritySign (Khovanov.writhe b.word))) = _
  rw [evaluate_addShift a ha,bracket]
  simp only [TwoPassTrace.normalize,show evaluate a []=0 from rfl,Rat.zero_add]

end Jones.ExactEvaluator
