import Proofs.CornerSingleMerge
import Proofs.SmoothingConflictCovers

/-! Evaluate the nonloop part of the second raw corner coefficient by signed covers. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube
open scoped Classical

private theorem singleMerge_cons_iff_of_nonloop (b : Braid) (base : Bool)
    (i : Fin b.word.length) (rest : List (Fin b.word.length)) (nd : (i :: rest).Nodup)
    (nonloop : ¬ CornerLoop b base i) :
    CornerSingleMerge b base (i :: rest) ↔ IndependentSwitchesFrom b (toggle (fun _ => base) i) rest := by
  have different := fun connected => nonloop ((corner_diagonal_connected_iff b.word base i).mp connected)
  have merges := (toggle_merges_iff b.word (fun _ => base) i).mpr different
  have perm : (i :: rest).Perm (rest ++ [i]) := by
    simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := [i]) (l₂ := rest))
  have atI : switchedCode base [i] = toggle (fun _ => base) i := by
    funext j
    simp [switchedCode, toggle]
  have shape : switchedCode base (i :: rest) = switchedCodeFrom (toggle (fun _ => base) i) rest := by
    calc
      switchedCode base (i :: rest) = switchedCode base (rest ++ [i]) :=
        switchedFrom_of_perm (fun _ => base) perm
      _ = switchedCodeFrom (switchedCode base [i]) rest :=
        switchedFrom_append (fun _ => base) rest [i] (perm.nodup_iff.mp nd)
      _ = switchedCodeFrom (toggle (fun _ => base) i) rest := by rw [atI]
  rw [cornerSingleMerge_iff_count b base _ nd, shape,
    ← maximal_switches_from_iff_independent (List.nodup_cons.mp nd).2]
  unfold MaximalSwitchesFrom
  change componentCount (rows b.word (toggle (fun _ => base) i)) + 1 = componentCount (cornerRows b.word base) at merges
  simp only [List.length_cons]
  omega

private theorem subsetSum_congr_sublist (xs : List α) {f g : List α → Int}
    (agree : ∀ picked, picked.Sublist xs → f picked = g picked) :
    sumOverSubsets f xs = sumOverSubsets g xs := by
  induction xs generalizing f g with
  | nil => exact agree [] .slnil
  | cons x xs ih =>
    simp only [sumOverSubsets]
    rw [ih (fun picked sub => agree picked (sub.cons x))]
    rw [ih (fun picked sub => agree (x :: picked) (sub.cons_cons x))]

/-- A fixed first nonloop consumes the only merge. Its later switches
contribute by a signed cover sum in the smoothing after the merge. -/
theorem sum_cornerSecondWeight_with_first_nonloop (b : Braid) (base side : Bool)
    (i : Fin b.word.length) (remaining : List (Fin b.word.length)) (nd : (i :: remaining).Nodup)
    (nonloop : ¬ CornerLoop b base i) :
    sumOverSubsets (fun picked => cornerSecondWeight b base (i :: picked)) remaining =
      -smoothingSignedCoverSum b (toggle (fun _ => base) i) side remaining := by
  rw [← smoothing_independent_sum_eq_signed_covers, ← Int.neg_one_mul, ← subsetSum_mul]
  apply subsetSum_congr_sublist
  intro picked sub
  have notIndependent : ¬ CornerIndependent b base (i :: picked) := fun h => nonloop (h.1 i (by simp))
  rw [cornerSecondWeight, ite_eq_right notIndependent,
    singleMerge_cons_iff_of_nonloop b base i picked ((sub.cons_cons i).nodup nd) nonloop]
  have size : ((i :: picked).length : Int) = (picked.length : Int) + 1 := by simp
  rw [size, paritySign_add_one, smoothingIndependentWeight]
  split <;> simp [*]

/-- Total contribution of selections containing at least one original nonloop. -/
noncomputable def cornerNonloopCoverSum (b : Braid) (base : Bool) (side : Fin b.word.length → Bool)
    (loops : List (Fin b.word.length)) : List (Fin b.word.length) → Int
  | [] => 0
  | i :: rest => cornerNonloopCoverSum b base side loops rest -
      smoothingSignedCoverSum b (toggle (fun _ => base) i) (side i) (rest ++ loops)

private theorem sum_cornerSecondWeight_nonloops (b : Braid) (base : Bool) (side : Fin b.word.length → Bool)
    (loops nonloops : List (Fin b.word.length)) (nd : (nonloops ++ loops).Nodup)
    (before : ∀ i ∈ nonloops, ¬ CornerLoop b base i) :
    sumOverSubsets (cornerSecondWeight b base) (nonloops ++ loops) =
      sumOverSubsets (cornerSecondWeight b base) loops + cornerNonloopCoverSum b base side loops nonloops := by
  induction nonloops with
  | nil => simp [cornerNonloopCoverSum]
  | cons i rest ih =>
    simp only [List.cons_append, sumOverSubsets, cornerNonloopCoverSum]
    rw [ih (List.nodup_cons.mp nd).2 (fun j hj => before j (List.mem_cons_of_mem _ hj)),
      sum_cornerSecondWeight_with_first_nonloop b base (side i) i (rest ++ loops) nd (before i (by simp))]
    omega

private theorem cornerSingleMerge_perm {b : Braid} {base : Bool} {left right : List (Fin b.word.length)}
    (perm : left.Perm right) : CornerSingleMerge b base left ↔ CornerSingleMerge b base right := by
  constructor
  · rintro ⟨witness, rest, shape, merge, independent⟩
    exact ⟨witness, rest, perm.symm.trans shape, merge, independent⟩
  · rintro ⟨witness, rest, shape, merge, independent⟩
    exact ⟨witness, rest, perm.trans shape, merge, independent⟩

private theorem cornerSecondWeight_perm (b : Braid) (base : Bool) {left right : List (Fin b.word.length)}
    (perm : left.Perm right) : cornerSecondWeight b base left = cornerSecondWeight b base right := by
  have independent : CornerIndependent b base left ↔ CornerIndependent b base right := by
    simp only [CornerIndependent, perm.mem_iff]
  simp [cornerSecondWeight, independent, cornerSingleMerge_perm perm, perm.length_eq]

/-- The second raw coefficient is the sum of the contribution supported
on the original loops and the signed covers taken after a first merge. -/
theorem corner_second_coefficient_eq_nonloop_covers (b : Braid) (base : Bool)
    (side : Fin b.word.length → Bool) :
    let loops := (List.finRange b.word.length).filter (fun i => decide (CornerLoop b base i))
    let nonloops := (List.finRange b.word.length).filter (fun i => !decide (CornerLoop b base i))
    reducedChainEulerCoefficient b (secondQuantum b base) = cornerSign b base *
      (sumOverSubsets (cornerSecondWeight b base) loops + cornerNonloopCoverSum b base side loops nonloops) := by
  let all := List.finRange b.word.length
  let isLoop (i : Fin b.word.length) : Bool := decide (CornerLoop b base i)
  let loops := all.filter isLoop
  let nonloops := all.filter (fun i => !isLoop i)
  have partition : (nonloops ++ loops).Perm all := by
    simpa only [nonloops, loops, Bool.not_not] using List.filter_append_perm (fun i => !isLoop i) all
  have nd := partition.nodup_iff.mpr (List.nodup_finRange _)
  have before (i : Fin b.word.length) (hi : i ∈ nonloops) : ¬ CornerLoop b base i := by
    simpa [isLoop] using (List.mem_filter.mp hi).2
  have size : all.length = b.word.length := List.length_finRange
  have enumerated := choices_subsetSum base all (cornerSecondWeight b base)
  rw [size] at enumerated
  change _ = _ * (sumOverSubsets (cornerSecondWeight b base) loops + cornerNonloopCoverSum b base side loops nonloops)
  rw [corner_second_coefficient,
    List.map_congr_left (fun c _ => congrArg (cornerSecondWeight b base) (chosen_finRange base c).symm),
    List.attach_map_val (f := fun bits => cornerSecondWeight b base
      (chosenEntries base all bits)), enumerated, ← subsetSum_perm partition _ (cornerSecondWeight_perm b base),
    sum_cornerSecondWeight_nonloops b base side loops nonloops nd before]

/-- If each potential first nonloop leaves an eligible isolated loop,
the contribution from choices of original nonloops vanishes. -/
theorem cornerNonloopCoverSum_eq_zero_of_isolated_after_switch (b : Braid) (base : Bool)
    (side : Fin b.word.length → Bool) (loops nonloops : List (Fin b.word.length))
    (isolated : ∀ earlier i rest, nonloops = earlier ++ i :: rest →
      let bits := toggle (fun _ => base) i
      let eligible := rest ++ loops
      ∃ j ∈ eligible, LoopAt b bits j ∧
        ∀ k ∈ eligible, LoopAt b bits k → smoothingTag b bits k ≠ smoothingTag b bits j →
          LoopAt b (switchedCodeFrom bits [k]) j) :
    cornerNonloopCoverSum b base side loops nonloops = 0 := by
  induction nonloops with
  | nil => rfl
  | cons i rest ih =>
    have tail : cornerNonloopCoverSum b base side loops rest = 0 := by
      apply ih
      intro earlier j suffix eq
      exact isolated (i :: earlier) j suffix (congrArg (i :: ·) eq)
    obtain ⟨j, hj, loop, compatible⟩ := isolated [] i rest rfl
    have cancels := smoothing_independent_sum_eq_zero_of_isolated b (toggle (fun _ => base) i)
      (rest ++ loops) hj loop compatible
    rw [cornerNonloopCoverSum, tail, ← smoothing_independent_sum_eq_signed_covers, cancels, Int.sub_zero]

end Jones.Khovanov.Adequacy
