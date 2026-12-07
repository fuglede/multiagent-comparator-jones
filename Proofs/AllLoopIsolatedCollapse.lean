import Proofs.AllLoopCornerExcess
import Proofs.SingletonCollapseCounts
import Proofs.SixExcessDetection

/-! Remove isolated all-loop crossings by successive singleton cuts. -/
namespace Jones.Khovanov.Adequacy

open scoped Classical

/-- Any selected isolated crossings at an all-loop corner can be
removed. Each removal decreases both word length and braid width by one. -/
theorem collapse_isolated_corner_crossings (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) (removed : List (Fin b.word.length))
    (distinct : removed.Nodup) (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i) :
    ∃ small : Braid, MarkovEquivalent b small ∧ small.gaps + removed.length = b.gaps ∧
      small.word.length + removed.length = b.word.length := by
  let generators := removed.map fun i => b.word[i.val].index
  have genND : generators.Nodup := by
    apply List.pairwise_map.mpr
    exact distinct.imp_of_mem fun {i j} hi _ ne same => ne
      (isolated_corner_generator_unique b base allLoops (isolated i hi) same)
  have once (index) (h : index ∈ generators) : (b.word.map Crossing.index).count index = 1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact isolated_corner_generator_count_one b base allLoops (isolated i hi)
  obtain ⟨small, move, width, length⟩ := SingletonCut.collapse_singleton_generators b generators genND once
  exact ⟨small, move, by simpa [generators] using width, by simpa [generators] using length⟩

/-- A braid with an all-loop corner has a Markov-equivalent word whose
length is the number of nonisolated crossings at that corner. -/
theorem collapse_all_isolated_corner_crossings (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    ∃ small : Braid, MarkovEquivalent b small ∧ small.word.length = (cornerNonisolatedCrossings b base).length := by
  let iso := fun i : Fin b.word.length => decide (IsolatedCornerLoop b base i)
  let all := List.finRange b.word.length
  let removed := all.filter iso
  have size := (List.filter_append_perm iso all).length_eq
  change (removed ++ cornerNonisolatedCrossings b base).length = all.length at size
  rw [List.length_append, show all.length = b.word.length from List.length_finRange] at size
  obtain ⟨small, move, _, length⟩ := collapse_isolated_corner_crossings b base allLoops removed
    ((List.nodup_finRange _).filter _) (fun i h => of_decide_eq_true (List.mem_filter.mp h).2)
  exact ⟨small, move, by omega⟩

/-- Jones detects the unknot for closures that have an all-loop corner
with at most ten nonisolated crossings, including every conflict rank. -/
theorem detects_of_all_loops_with_nonisolated_count_le_ten (b : Braid) (knot : IsKnot b)
    (base : Bool) (unit : jonesCoefficient b = oneCoefficient)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (shortCore : (cornerNonisolatedCrossings b base).length ≤ 10) : IsUnknot b := by
  obtain ⟨small, move, length⟩ := collapse_all_isolated_corner_crossings b base allLoops
  have smallKnot := SingletonCut.isKnot_of_markov move knot
  have smallUnit := (jonesCoefficient_markov move).symm.trans unit
  exact move.trans (Jones.detectsUnknot_of_word_length_le_ten small smallKnot smallUnit (length ▸ shortCore))

end Jones.Khovanov.Adequacy
