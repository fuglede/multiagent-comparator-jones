import Proofs.AllLoopCornerExcess
import Proofs.OverlapPartition
import Proofs.ResolutionThreeRoutings
import Proofs.SingletonCollapseCounts
import Proofs.SingletonCutOverlapCircles
import Proofs.TwoSideSwitchCount

/-! A singleton generator of an all-loop corner separates two all-loop corners. -/

namespace Jones.Khovanov.Adequacy

open ComponentGraph ConcreteCube ResolutionThreeRoutings SmoothingOrientation
open ResolutionColumnInterval
open ResolutionComponents (closedEdges)
open scoped Classical

private theorem cornerRows_map (word : BraidWord n) (base : Bool) :
    cornerRows word base = word.map (smoothingRow base) := by
  have mapped : word.map (smoothingRow base) =
      List.ofFn (fun i : Fin word.length => smoothingRow base word[i.val]) := by
    change _ = List.ofFn (smoothingRow base ∘ fun i : Fin word.length => word[i.val])
    rw [← List.map_ofFn, List.ofFn_getElem]
  rw [cornerRows, ConcreteCube.rows, orientedRows, List.map_ofFn, mapped]
  congr 1
  funext i
  cases h : word[i.val].sign <;> cases base <;> simp [atCrossing, smoothingRow, toRouting, h]

/-- Every crossing is a loop when the corner resolution has one circle. -/
theorem all_corner_loops_of_circleCount_eq_one (b : Braid) (base : Bool)
    (single : componentCount (cornerRows b.word base) = 1) :
    ∀ i : Fin b.word.length, CornerLoop b base i := by
  intro i
  have ends := crossingDiagonal_endpoints b i
  apply (corner_diagonal_connected_iff b.word base i).mp
  exact SingletonCut.closed_connected_of_count_one _ single
    (by simpa [crossingDiagonal] using ends.1) (by simpa [crossingDiagonal] using ends.2)

private theorem grouped_cornerRows (base : Bool) (s : Sign)
    (low : BraidWord left) (high : BraidWord right) :
    cornerRows (SingletonCut.word s low high) base =
      SingletonCut.rows (smoothingRow base ⟨SingletonCut.seam left right,s⟩).2
        (cornerRows low base) (cornerRows high base) := by
  simp only [cornerRows_map, SingletonCut.word, SingletonCut.rows, List.map_cons, List.map_append,
    List.map_map]
  rfl

/-- At a one-circle corner of a grouped singleton cut, the seam is a
cap and cup, and each factor corner has one circle. -/
theorem singleton_grouped_corner_counts (base : Bool) (s : Sign)
    (low : BraidWord left) (high : BraidWord right)
    (single : componentCount (cornerRows (SingletonCut.word s low high) base) = 1) :
    (smoothingRow base ⟨SingletonCut.seam left right,s⟩).2 = .capCup ∧
      componentCount (cornerRows low base) = 1 ∧ componentCount (cornerRows high base) = 1 := by
  rw [grouped_cornerRows] at single
  have lowPositive := componentCount_positive (cornerRows low base)
  have highPositive := componentCount_positive (cornerRows high base)
  cases e : (smoothingRow base ⟨SingletonCut.seam left right,s⟩).2 with
  | vertical =>
    rw [e, SingletonCut.count_vertical] at single
    omega
  | crossed =>
    cases base <;> cases s <;> cases e
  | capCup =>
    rw [e] at single
    have counts := SingletonCut.count_capCup (orientedRows low (fun _ => base))
      (orientedRows high (fun _ => base))
    change componentCount (SingletonCut.rows .capCup (cornerRows low base) (cornerRows high base)) + 1 =
      componentCount (cornerRows low base) + componentCount (cornerRows high base) at counts
    rw [single] at counts
    exact ⟨rfl, by omega, by omega⟩

/-- Splitting an all-loop knot at a singleton generator gives two
smaller knot factors with the same all-loop corner. -/
theorem all_loop_factors_at_singleton (b : Braid) (i : Fin b.gaps) (base : Bool)
    (once : (b.word.map Crossing.index).count i = 1) (knot : IsKnot b)
    (allLoops : ∀ j : Fin b.word.length, CornerLoop b base j) :
    ∃ low : BraidWord i.val, ∃ high : BraidWord (b.gaps - (i.val + 1)),
      MarkovEquivalent b (SingletonCut.overlap low high) ∧
      low.length + high.length + 1 = b.word.length ∧
      IsKnot ⟨i.val, low⟩ ∧ IsKnot ⟨b.gaps - (i.val + 1), high⟩ ∧
      (∀ j : Fin low.length, CornerLoop ⟨i.val, low⟩ base j) ∧
      ∀ j : Fin high.length, CornerLoop ⟨b.gaps - (i.val + 1), high⟩ base j := by
  have single := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  obtain ⟨n, w⟩ := b
  obtain ⟨front, c, back, rfl, rfl, unique⟩ := GeneratorCut.split_of_count_one w i once
  obtain ⟨⟨cut, bound⟩, s⟩ := c
  dsimp only at unique ⊢
  generalize size : n - (cut + 1) = right
  have total : n = cut + right + 1 := by omega
  subst n
  let c : Crossing (cut + right + 1) := ⟨SingletonCut.seam cut right, s⟩
  have grouped := GeneratorCut.group_singleton front back c unique
  have groupedCount := GeneratorCut.componentCount_map_group_singleton front back c unique
    (fun d => (smoothingRow base d).2)
  change componentCount ((front ++ c :: back).map (smoothingRow base)) =
    componentCount ((c :: (GeneratorCut.lower cut (back ++ front) ++
      GeneratorCut.upper cut (back ++ front))).map (smoothingRow base)) at groupedCount
  obtain ⟨low, high, hl, hh⟩ := SingletonCut.unshift_intervals (left := cut) (right := right) (back ++ front)
  change MarkovEquivalent ⟨cut + right + 1, front ++ c :: back⟩
    ⟨cut + right + 1, c :: (GeneratorCut.lower cut (back ++ front) ++
      GeneratorCut.upper cut (back ++ front))⟩ ∧ _ at grouped
  rw [← hl, ← hh] at grouped groupedCount
  change MarkovEquivalent ⟨cut + right + 1, front ++ c :: back⟩
    ⟨cut + right + 1, SingletonCut.word s low high⟩ ∧ _ at grouped
  have move := grouped.1.trans (SingletonCut.word_markov_overlap s low high)
  obtain ⟨lowKnot, highKnot⟩ := OverlapPartition.overlap_knot_factors low high
    (SingletonCut.isKnot_of_markov move knot)
  change componentCount (cornerRows (front ++ c :: back) base) = 1 at single
  rw [cornerRows_map] at single
  have groupedSingle : componentCount (cornerRows (SingletonCut.word s low high) base) = 1 := by
    rw [cornerRows_map]
    exact groupedCount.symm.trans single
  obtain ⟨_, lowSingle, highSingle⟩ := singleton_grouped_corner_counts base s low high groupedSingle
  have length := GeneratorCut.length_partition cut (back ++ front) unique
  rw [← hl, ← hh] at length
  simp only [List.length_map, List.length_append] at length
  have wordLength : low.length + high.length + 1 = (front ++ c :: back).length := by
    simp only [List.length_append, List.length_cons]
    omega
  exact ⟨low, high, move, wordLength, lowKnot, highKnot,
    all_corner_loops_of_circleCount_eq_one ⟨cut, low⟩ base lowSingle,
    all_corner_loops_of_circleCount_eq_one ⟨right, high⟩ base highSingle⟩

/-- At a singleton generator of an all-loop unit-Jones knot, the two
smaller knot factors also have unit Jones polynomial and the same all-loop corner. -/
theorem all_loop_unit_factors_at_singleton (b : Braid) (i : Fin b.gaps) (base : Bool)
    (once : (b.word.map Crossing.index).count i = 1) (knot : IsKnot b)
    (allLoops : ∀ j : Fin b.word.length, CornerLoop b base j)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ low : BraidWord i.val, ∃ high : BraidWord (b.gaps - (i.val + 1)),
      MarkovEquivalent b (SingletonCut.overlap low high) ∧
      low.length + high.length + 1 = b.word.length ∧
      IsKnot ⟨i.val, low⟩ ∧ IsKnot ⟨b.gaps - (i.val + 1), high⟩ ∧
      jonesCoefficient ⟨i.val, low⟩ = oneCoefficient ∧
      jonesCoefficient ⟨b.gaps - (i.val + 1), high⟩ = oneCoefficient ∧
      (∀ j : Fin low.length, CornerLoop ⟨i.val, low⟩ base j) ∧
      ∀ j : Fin high.length, CornerLoop ⟨b.gaps - (i.val + 1), high⟩ base j := by
  obtain ⟨low, high, move, length, lowKnot, highKnot, lowLoops, highLoops⟩ :=
    all_loop_factors_at_singleton b i base once knot allLoops
  obtain ⟨_, _, lowUnit, highUnit⟩ := OverlapPartition.overlap_unit_knot_factors low high
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit)
  exact ⟨low, high, move, length, lowKnot, highKnot, lowUnit, highUnit, lowLoops, highLoops⟩

private theorem cornerRows_overlap (base : Bool) (low : BraidWord left) (high : BraidWord right) :
    cornerRows (SingletonCut.overlap low high).word base =
      SingletonCut.overlapRows (cornerRows low base) (cornerRows high base) := by
  simp only [cornerRows_map, SingletonCut.overlap, SingletonCut.overlapRows, List.map_append, List.map_map]
  rfl

/-- Gluing two one-circle corner resolutions along their shared strand
again gives a one-circle corner. -/
theorem corner_circleCount_eq_one_of_overlap (base : Bool) (low : BraidWord left) (high : BraidWord right)
    (lowOne : componentCount (cornerRows low base) = 1)
    (highOne : componentCount (cornerRows high base) = 1) :
    componentCount (cornerRows (SingletonCut.overlap low high).word base) = 1 := by
  rw [cornerRows_overlap]
  apply SingletonCut.count_overlap_one _ _ lowOne highOne
  have count := SingletonCut.count_capCup (orientedRows low (fun _ => base))
    (orientedRows high (fun _ => base))
  change componentCount (SingletonCut.rows .capCup (cornerRows low base) (cornerRows high base)) + 1 =
    componentCount (cornerRows low base) + componentCount (cornerRows high base) at count
  omega

/-- Collapsing a singleton generator of an all-loop knot preserves
the all-loop corner, while removing one crossing and one strand. -/
theorem collapse_singleton_all_loop (b : Braid) (i : Fin b.gaps) (base : Bool)
    (once : (b.word.map Crossing.index).count i = 1) (knot : IsKnot b)
    (allLoops : ∀ j : Fin b.word.length, CornerLoop b base j) :
    ∃ small : Braid, MarkovEquivalent b small ∧ small.gaps + 1 = b.gaps ∧
      small.word.length + 1 = b.word.length ∧
      ∀ j : Fin small.word.length, CornerLoop small base j := by
  obtain ⟨low, high, move, length, lowKnot, highKnot, lowLoops, highLoops⟩ :=
    all_loop_factors_at_singleton b i base once knot allLoops
  let small := SingletonCut.overlap low high
  have count := corner_circleCount_eq_one_of_overlap base low high
    (corner_circleCount_eq_one_of_all_loops ⟨_,low⟩ lowKnot base lowLoops)
    (corner_circleCount_eq_one_of_all_loops ⟨_,high⟩ highKnot base highLoops)
  refine ⟨small, move, ?_, ?_, all_corner_loops_of_circleCount_eq_one small base count⟩
  · have bound := i.isLt
    change i.val + (b.gaps - (i.val + 1)) + 1 = b.gaps
    omega
  · simpa only [small, SingletonCut.overlap, List.length_append, List.length_map] using length

/-- Every all-loop knot has a Markov-equivalent all-loop representative
in which each generator occurs at least twice. -/
theorem all_loop_representative_without_singletons (b : Braid) (base : Bool)
    (knot : IsKnot b) (allLoops : ∀ j : Fin b.word.length, CornerLoop b base j) :
    ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧ small.gaps ≤ b.gaps ∧
      small.word.length + b.gaps = b.word.length + small.gaps ∧
      (∀ j : Fin small.word.length, CornerLoop small base j) ∧
      ∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2 := by
  by_cases some : ∃ i : Fin b.gaps, (b.word.map Crossing.index).count i = 1
  · obtain ⟨i, once⟩ := some
    obtain ⟨next, move, width, length, loops⟩ := collapse_singleton_all_loop b i base once knot allLoops
    have nextKnot := SingletonCut.isKnot_of_markov move knot
    obtain ⟨small, finish, smallKnot, narrow, excess, allSmall, multiple⟩ :=
      all_loop_representative_without_singletons next base nextKnot loops
    exact ⟨small, move.trans finish, smallKnot, by omega, by omega, allSmall, multiple⟩
  · obtain ⟨_, _, counts⟩ := GeneratorRepetition.extra_indices_after_two b knot
      (fun i once => some ⟨i, once⟩)
    exact ⟨b, .refl b, knot, Nat.le_refl _, rfl, allLoops, fun i => by rw [counts i]; omega⟩
termination_by b.gaps
decreasing_by omega

private theorem same_side_of_connection_at_cut (b : Braid) (bits : Fin b.word.length → Bool)
    (i : Fin b.word.length)
    (unique : ∀ j : Fin b.word.length, b.word[j.val].index = b.word[i.val].index → j = i)
    (vertical : (atCrossing b.word bits i).2 = false)
    {x y : Vertex} (path : Connected (closedEdges (rows b.word bits)) x y) :
    inColumns 0 b.word[i.val].index.val x.2 = inColumns 0 b.word[i.val].index.val y.2 := by
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | edge member =>
    apply closed_mem_columns _ member
    intro row present
    unfold rows orientedRows at present
    obtain ⟨smooth, hs, rfl⟩ := List.mem_map.mp present
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    by_cases same : j = i
    · subst j
      exact .inl (.inl (by simp [toRouting, vertical]))
    · have off : b.word[j.val].index.val ≠ b.word[i.val].index.val :=
        fun eq => same (unique j (Fin.ext eq))
      change _ ∨ (0 ≤ b.word[j.val].index.val ∧ _)
      by_cases below : b.word[j.val].index.val < b.word[i.val].index.val
      · exact .inr ⟨Nat.zero_le _, by
          change b.word[j.val].index.val + 1 ≤ 0 + b.word[i.val].index.val
          omega⟩
      · exact .inl (.inr (.inr (by
          change 0 + b.word[i.val].index.val < b.word[j.val].index.val
          omega)))

/-- A loop at a singleton generator is isolated. Switching it separates
the two column intervals, and each other saddle has both tails in one interval. -/
theorem isolated_corner_loop_of_generator_unique (b : Braid) (base : Bool)
    (i : Fin b.word.length) (loop : CornerLoop b base i)
    (unique : ∀ j : Fin b.word.length, b.word[j.val].index = b.word[i.val].index → j = i) :
    IsolatedCornerLoop b base i := by
  let bits : Fin b.word.length → Bool := fun _ => base
  let side := fun v : Vertex => inColumns 0 b.word[i.val].index.val v.2
  have different : side (saddleTails b.word i).1 ≠ side (saddleTails b.word i).2 := by
    simp [side, saddleTails, source_column, inColumns]
  have loopPath := (cornerLoop_iff_tails b base i).mp loop
  have cap : (atCrossing b.word bits i).2 = true := by
    cases tag : (atCrossing b.word bits i).2 with
    | false => exact (different (same_side_of_connection_at_cut b bits i unique tag loopPath)).elim
    | true => rfl
  have vertical : (atCrossing b.word (toggle bits i) i).2 = false := by
    cases hs : b.word[i.val].sign <;>
      simp_all [atCrossing, toggle]
  have onSide {x y : Vertex} (path : Connected (closedEdges (rows b.word (toggle bits i))) x y) :
      side x = side y :=
    same_side_of_connection_at_cut b (toggle bits i) i unique vertical path
  have split := (toggle_splits_iff b.word bits i).mpr loopPath
  have splitPaths := (split_partitions b.word bits i split).2.2
  refine ⟨loop, ?_⟩
  intro j ne otherLoop
  have code : switchedCode base [i] = toggle bits i := by
    funext k
    simp [switchedCode, toggle, bits]
  rw [LoopsCompatible, code]
  have sameSide : side (saddleTails b.word j).1 = side (saddleTails b.word j).2 := by
    have away : b.word[j.val].index.val ≠ b.word[i.val].index.val :=
      fun eq => ne (unique j (Fin.ext eq))
    simp only [side, saddleTails, source_column, inColumns, Nat.zero_le, true_and, Nat.zero_add]
    by_cases below : b.word[j.val].index.val < b.word[i.val].index.val
    · simp [Nat.le_of_lt below, Nat.succ_le_of_lt below]
    · have above : b.word[i.val].index.val < b.word[j.val].index.val := by omega
      simp [Nat.not_le.mpr above, Nat.not_le.mpr (by omega : b.word[i.val].index.val < b.word[j.val].index.val + 1)]
  rcases splitPaths _ _ ((cornerLoop_iff_tails b base j).mp otherLoop) with joined | ⟨left,right⟩ | ⟨left,right⟩
  · exact joined
  · exact (different ((onSide left).symm.trans (sameSide.trans (onSide right).symm))).elim
  · exact (different ((onSide right).trans (sameSide.symm.trans (onSide left)))).elim

/-- At an all-loop corner, the isolated loops are exactly the crossings
whose generators occur once in the entire word. -/
theorem isolated_corner_loop_iff_generator_count_one (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) (i : Fin b.word.length) :
    IsolatedCornerLoop b base i ↔ (b.word.map Crossing.index).count b.word[i.val].index = 1 := by
  refine ⟨isolated_corner_generator_count_one b base allLoops, ?_⟩
  intro once
  apply isolated_corner_loop_of_generator_unique b base i (allLoops i)
  intro j same
  apply Classical.byContradiction
  intro ne
  let indexAt := fun k : Fin b.word.length => b.word[k.val].index
  let selected := (List.finRange b.word.length).filter fun k => indexAt k == indexAt i
  have indices : (List.finRange b.word.length).map indexAt = b.word.map Crossing.index := by
    change (List.ofFn id).map indexAt = _
    rw [List.map_ofFn]
    have mapped := List.map_ofFn (g := Crossing.index) (f := fun k : Fin b.word.length => b.word[k.val])
    rw [List.ofFn_getElem] at mapped
    exact mapped.symm
  have selectedLength : selected.length = 1 := by
    change (b.word.map Crossing.index).count (indexAt i) = 1 at once
    rw [← indices, List.count_eq_length_filter, List.filter_map, List.length_map] at once
    exact once
  have pair : ([j, i] : List (Fin b.word.length)) ⊆ selected := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [selected, indexAt, same]
  have length := (show ([j, i] : List (Fin b.word.length)).Nodup by simp [ne]).length_le_of_subset pair
  simp [selectedLength] at length

/-- At an all-loop corner, the list of nonisolated crossings can be read
from the generator multiplicities alone. -/
theorem cornerNonisolatedCrossings_eq_repeatedGeneratorCrossings (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    cornerNonisolatedCrossings b base = SingletonCut.repeatedGeneratorCrossings b := by
  apply List.filter_congr
  intro i _
  have member : b.word[i.val].index ∈ b.word.map Crossing.index :=
    List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩
  have positive := List.count_pos_iff.mpr member
  have isolated := isolated_corner_loop_iff_generator_count_one b base allLoops i
  rw [← decide_not, decide_eq_decide, isolated]
  omega

end Jones.Khovanov.Adequacy
