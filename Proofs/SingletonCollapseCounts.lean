import Proofs.SingletonWidthReduction

/-! Singleton cuts preserve the multiplicities of all surviving generators. -/
namespace Jones.SingletonCut

open ResolutionColumnInterval

private def indexAfterCut (cut old : Nat) : Nat := if old < cut then old else old - 1

private theorem indexAfterCut_injective {cut x y : Nat} (hx : x ≠ cut) (hy : y ≠ cut)
    (same : indexAfterCut cut x = indexAfterCut cut y) : x = y := by
  unfold indexAfterCut at same
  split at same <;> split at same <;> omega

private theorem countIndex_eq_countP {n : Nat} (word : BraidWord n) (i : Fin n) :
    (word.map Crossing.index).count i = word.countP fun x => x.index.val == i.val := by
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply, beq_iff_eq, Fin.ext_iff]

private theorem countIndex_eq_count_nat {n : Nat} (word : BraidWord n) (i : Fin n) :
    (word.map Crossing.index).count i = (word.map fun x => x.index.val).count i.val := by
  rw [countIndex_eq_countP, List.count_eq_countP, List.countP_map]
  rfl

private theorem cut_partition_perm (cut : Nat) (word : BraidWord n)
    (missing : ∀ c ∈ word, c.index.val ≠ cut) :
    (GeneratorCut.lower cut word ++ GeneratorCut.upper cut word).Perm word := by
  have complement : GeneratorCut.upper cut word = word.filter (fun c => !decide (c.index.val < cut)) := by
    apply List.filter_congr
    intro c hc
    change decide (cut < c.index.val) = !decide (c.index.val < cut)
    by_cases low : c.index.val < cut
    · have high : ¬ cut < c.index.val := by omega
      simp [low, high]
    · have high : cut < c.index.val := by have := missing c hc; omega
      simp [low, high]
  rw [complement]
  exact List.filter_append_perm _ word

private theorem overlap_indices_after_cut (low : BraidWord left) (high : BraidWord right)
    {tail : BraidWord (left + right + 1)}
    (lowRows : low.map (liftCrossing 0 (by omega)) = GeneratorCut.lower left tail)
    (highRows : high.map (liftCrossing (left + 1) (by omega)) = GeneratorCut.upper left tail)
    (absent : ∀ c ∈ tail, c.index.val ≠ left) :
    ((overlap low high).word.map fun x => x.index.val).Perm
      (tail.map fun x => indexAfterCut left x.index.val) := by
  let newIndex := fun x : Crossing (left + right + 1) => indexAfterCut left x.index.val
  have lowerMap : (low.map (liftCrossing 0 (by omega : 0 + left ≤ left + right))).map (fun c => c.index.val) =
      (GeneratorCut.lower left tail).map newIndex := by
    rw [← lowRows, List.map_map, List.map_map]
    apply List.map_congr_left
    intro c _
    have h := c.index.isLt
    simp [newIndex, liftCrossing, liftRow, indexAfterCut, h]
  have upperMap : (high.map (liftCrossing left (by omega : left + right ≤ left + right))).map (fun c => c.index.val) =
      (GeneratorCut.upper left tail).map newIndex := by
    rw [← highRows, List.map_map, List.map_map]
    apply List.map_congr_left
    intro c _
    change c.index.val + left = indexAfterCut left (c.index.val + (left + 1))
    unfold indexAfterCut
    split <;> omega
  unfold overlap
  rw [List.map_append, lowerMap, upperMap, ← List.map_append]
  exact (cut_partition_perm left tail absent).map newIndex

/-- Collapse a singleton generator and keep a one-to-one relabeling
of every surviving generator with the same multiplicity. -/
theorem collapse_singleton_with_survivor_counts (b : Braid) (i : Fin b.gaps)
    (once : (b.word.map Crossing.index).count i = 1) :
    ∃ small : Braid, ∃ rename : (j : Fin b.gaps) → j ≠ i → Fin small.gaps,
      MarkovEquivalent b small ∧ small.gaps + 1 = b.gaps ∧ small.word.length + 1 = b.word.length ∧
      (∀ j h, (small.word.map Crossing.index).count (rename j h) = (b.word.map Crossing.index).count j) ∧
      (∀ j k hj hk, rename j hj = rename k hk → j = k) := by
  obtain ⟨n, w⟩ := b
  obtain ⟨front, c, back, hw, hc, unique⟩ := GeneratorCut.split_of_count_one w i once
  subst w i
  obtain ⟨⟨cut, bound⟩, s⟩ := c
  dsimp only at unique
  generalize size : n - (cut + 1) = width
  have dim : n = cut + width + 1 := by omega
  subst n
  let tail := back ++ front
  obtain ⟨low, high, hl, hh⟩ := unshift_intervals (left := cut) (right := width) tail
  have grouped := GeneratorCut.group_singleton front back (⟨seam cut width, s⟩ : Crossing (cut + width + 1)) unique
  dsimp only [seam] at grouped
  rw [← hl, ← hh] at grouped
  let small := overlap low high
  have lengths := GeneratorCut.length_partition cut tail unique
  rw [← hl, ← hh] at lengths
  simp only [List.length_map] at lengths
  let rename (j : Fin (cut + width + 1)) (h : j ≠ (⟨cut, bound⟩ : Fin (cut + width + 1))) : Fin small.gaps :=
    ⟨indexAfterCut cut j.val, by
      have notCut : j.val ≠ cut := fun eq => h (Fin.ext eq)
      have size := j.isLt
      change indexAfterCut cut j.val < cut + width
      unfold indexAfterCut
      split <;> omega⟩
  refine ⟨small, rename, grouped.1.trans (word_markov_overlap s low high), rfl, ?_, ?_, ?_⟩
  · simp only [small, overlap, List.length_append, List.length_map, List.length_cons]
    simp only [tail, List.length_append] at lengths
    omega
  · intro j hj
    have counts := overlap_indices_after_cut low high hl hh unique
    have different : j.val ≠ cut := fun eq => hj (Fin.ext eq)
    calc
      _ = ((small.word.map fun x => x.index.val).count (rename j hj).val) := countIndex_eq_count_nat _ _
      _ = (tail.map fun x => indexAfterCut cut x.index.val).count (indexAfterCut cut j.val) := counts.count_eq _
      _ = tail.countP (fun x => x.index.val == j.val) := by
        rw [List.count_eq_countP, List.countP_map]
        apply List.countP_congr
        intro x hx
        simp only [Function.comp_apply, beq_iff_eq]
        exact ⟨indexAfterCut_injective (unique x hx) different, congrArg (indexAfterCut cut)⟩
      _ = _ := by
        rw [countIndex_eq_countP]
        simp only [tail, List.countP_append, List.countP_cons]
        have zero : ((⟨⟨cut, bound⟩, s⟩ : Crossing (cut + width + 1)).index.val == j.val) = false :=
          beq_eq_false_iff_ne.mpr different.symm
        rw [zero]
        simp
        omega
  · intro j k hj hk eq
    have neqJ : j.val ≠ cut := fun h => hj (Fin.ext h)
    have neqK : k.val ≠ cut := fun h => hk (Fin.ext h)
    exact Fin.ext (indexAfterCut_injective neqJ neqK (congrArg Fin.val eq))

/-- Eliminate any list of distinct singleton generators. The gap count
and word length both drop by the length of the list. -/
theorem collapse_singleton_generators (b : Braid) (chosen : List (Fin b.gaps)) (distinct : chosen.Nodup)
    (once : ∀ i ∈ chosen, (b.word.map Crossing.index).count i = 1) :
    ∃ small : Braid, MarkovEquivalent b small ∧ small.gaps + chosen.length = b.gaps ∧
      small.word.length + chosen.length = b.word.length := by
  cases chosen with
  | nil => exact ⟨b, .refl _, rfl, rfl⟩
  | cons i rest =>
    obtain ⟨next, rename, move, width, length, counts, injective⟩ :=
      collapse_singleton_with_survivor_counts b i (once i List.mem_cons_self)
    have present (j) (hj : j ∈ rest) : j ≠ i := fun same => (List.nodup_cons.mp distinct).1 (same ▸ hj)
    let tail := rest.pmap rename present
    have tailND : tail.Nodup := by
      apply (List.pairwise_pmap present).mpr
      exact (List.nodup_cons.mp distinct).2.imp fun different h1 h2 eq => different (injective _ _ h1 h2 eq)
    have tailOnce (j) (hj : j ∈ tail) : (next.word.map Crossing.index).count j = 1 := by
      obtain ⟨k, hk, rfl⟩ := List.mem_pmap.mp hj
      exact (counts k (present k hk)).trans (once k (List.mem_cons_of_mem _ hk))
    have tailLength : tail.length = rest.length := List.length_pmap
    obtain ⟨small, later, width', length'⟩ := collapse_singleton_generators next tail tailND tailOnce
    exact ⟨small, move.trans later, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
termination_by b.gaps
decreasing_by omega

/-- The crossings at generators that occur at least twice in the word. -/
def repeatedGeneratorCrossings (b : Braid) : List (Fin b.word.length) :=
  let indices := b.word.map Crossing.index
  (List.finRange b.word.length).filter fun i => 1 < indices.count b.word[i.val].index

/-- After removing every singleton generator, the resulting word has
one letter for each original crossing at a repeated generator. -/
theorem collapse_all_singleton_generators (b : Braid) :
    ∃ small : Braid, MarkovEquivalent b small ∧ small.word.length = (repeatedGeneratorCrossings b).length := by
  let indices := b.word.map Crossing.index
  let single := fun i : Fin b.gaps => decide (indices.count i = 1)
  let chosen := indices.filter single
  have once (i : Fin b.gaps) (hi : i ∈ chosen) : indices.count i = 1 :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  have distinct : chosen.Nodup := by
    apply List.nodup_iff_count_of_mem.mpr
    intro i hi
    have keeps : single i = true := (List.mem_filter.mp hi).2
    exact (List.count_filter keeps).trans (once i hi)
  obtain ⟨small, move, _, hlen⟩ := collapse_singleton_generators b chosen distinct once
  let repeated := fun i : Fin b.gaps => decide (1 < indices.count i)
  have filterEq : indices.filter (fun i => !single i) = indices.filter repeated := by
    apply List.filter_congr
    intro i member
    have positive := List.count_pos_iff.mpr member
    change (!decide (indices.count i = 1)) = decide (1 < indices.count i)
    rw [← decide_not, decide_eq_decide]
    omega
  have partition := (List.filter_append_perm single indices).length_eq
  rw [List.length_append, filterEq, List.length_map] at partition
  have indexed : (List.finRange b.word.length).map (fun i => b.word[i.val].index) = indices := by
    change (List.ofFn id).map _ = _
    rw [List.map_ofFn]
    have mapped := List.map_ofFn (g := Crossing.index) (f := fun i : Fin b.word.length => b.word[i.val])
    rw [List.ofFn_getElem] at mapped
    exact mapped.symm
  have repeatedLength : (indices.filter repeated).length = (repeatedGeneratorCrossings b).length := by
    calc
      _ = (((List.finRange b.word.length).map fun i => b.word[i.val].index).filter repeated).length :=
        congrArg (fun js => (js.filter repeated).length) indexed.symm
      _ = _ := by
        rw [List.filter_map, List.length_map]
        rfl
  change chosen.length + (indices.filter repeated).length = b.word.length at partition
  exact ⟨small, move, by omega⟩

end Jones.SingletonCut
