import Proofs.ClosurePermutation
import Init.Data.List.FinRange
import Init.Data.List.Nat.Count

/-!
# An obstruction to isolated double generators

A generator that occurs twice in a knot word must have a repeated
neighbor. The proof uses the strand permutation and is independent of
the signs of the crossings.
-/

namespace Jones.GeneratorRepetition

open ClosurePermutation

private theorem follow_append (u v : List (Fin n)) (x : Nat) :
    follow (u ++ v) x = follow v (follow u x) := List.foldl_append

private theorem follow_preserves (indices : List (Fin n)) (p : Nat → Prop)
    (localMove : ∀ i ∈ indices, ∀ x, p (swap i.val x) ↔ p x) (x : Nat) :
    p (follow indices x) ↔ p x := by
  induction indices generalizing x with
  | nil => rfl
  | cons i tail ih =>
    change p (follow tail (swap i.val x)) ↔ p x
    exact (ih (fun j hj => localMove j (List.mem_cons_of_mem _ hj)) _).trans
      (localMove i List.mem_cons_self x)

private theorem follow_cut (indices : List (Fin n)) (i : Fin n) (missing : i ∉ indices) (x : Nat) :
    follow indices x ≤ i.val ↔ x ≤ i.val := by
  apply follow_preserves indices (· ≤ i.val) _ x
  intro j hj y
  have ne : j.val ≠ i.val := fun h => missing ((Fin.ext h) ▸ hj)
  unfold swap
  split <;> first | omega | (split <;> omega)

private theorem follow_fixes_if_avoids (indices : List (Fin n)) (x : Nat)
    (avoid : ∀ j ∈ indices, j.val ≠ x ∧ j.val + 1 ≠ x) : follow indices x = x := by
  induction indices with
  | nil => rfl
  | cons j tail ih =>
    change follow tail (swap j.val x) = x
    have ⟨a, b⟩ := avoid j List.mem_cons_self
    rw [show swap j.val x = x by simp [swap, a.symm, b.symm]]
    exact ih fun i hi => avoid i (List.mem_cons_of_mem _ hi)

private theorem no_single_cycle (indices : List (Fin n)) (p : Nat → Prop)
    (invariant : ∀ x, p (follow indices x) ↔ p x)
    {a b : Nat} (ha : a ≤ n) (hb : b ≤ n) (inside : p a) (outside : ¬ p b) :
    cycleCount indices ≠ 1 := by
  intro one
  have h := (cycleCount_one_iff indices).mp one
    (⟨a, by omega⟩ : Fin (n + 1)) (⟨b, by omega⟩ : Fin (n + 1))
  exact outside ((h.invariant invariant).mp inside)

private theorem no_single_cycle_after_rotation (u v : List (Fin n)) (p : Nat → Prop)
    (invariant : ∀ x, p (follow (v ++ u) x) ↔ p x)
    {a b : Nat} (ha : a ≤ n) (hb : b ≤ n) (inside : p a) (outside : ¬ p b) :
    cycleCount (u ++ v) ≠ 1 := by
  have pull (x : Nat) : p (follow u (follow (u ++ v) x)) ↔ p (follow u x) := by
    simpa only [follow_append] using invariant (follow u x)
  have inv (x : Nat) : follow u (follow u.reverse x) = x := by
    simpa only [List.reverse_reverse] using follow_reverse u.reverse x
  exact no_single_cycle (u ++ v) (fun x => p (follow u x)) pull
    (Nat.le_of_lt_succ (follow_valid u.reverse _ (Nat.lt_succ_of_le ha)))
    (Nat.le_of_lt_succ (follow_valid u.reverse _ (Nat.lt_succ_of_le hb)))
    (by simpa only [inv] using inside) (by simpa only [inv] using outside)

private abbrev NoLeft (i : Fin n) (word : List (Fin n)) : Prop :=
  ∀ j ∈ word, j.val + 1 ≠ i.val

private abbrev NoRight (i : Fin n) (word : List (Fin n)) : Prop :=
  ∀ j ∈ word, j.val ≠ i.val + 1

private theorem fixes_left (word : List (Fin n)) (i : Fin n)
    (missing : i ∉ word) (left : NoLeft i word) : follow word i.val = i.val :=
  follow_fixes_if_avoids word i.val fun j hj => ⟨fun h => missing ((Fin.ext h) ▸ hj), left j hj⟩

private theorem fixes_right (word : List (Fin n)) (i : Fin n)
    (missing : i ∉ word) (right : NoRight i word) : follow word (i.val + 1) = i.val + 1 :=
  follow_fixes_if_avoids word (i.val + 1) fun j hj =>
    ⟨right j hj, fun h => by
      have eq : j.val = i.val := by omega
      exact missing ((Fin.ext eq) ▸ hj)⟩

private theorem fixed_invariant (indices : List (Fin n)) (a : Nat)
    (fixed : follow indices a = a) (x : Nat) : follow indices x = a ↔ x = a := by
  constructor
  · intro h
    rw [← fixed] at h
    simpa only [follow_reverse] using congrArg (follow indices.reverse) h
  · rintro rfl
    exact fixed

private theorem follow_commutes_of_fixed (indices : List (Fin n)) (i x : Nat)
    (left : follow indices i = i) (right : follow indices (i+1) = i+1) :
    follow indices (swap i x) = swap i (follow indices x) := by
  by_cases atLeft : x = i
  · subst x
    simp [swap, left, right]
  by_cases atRight : x = i+1
  · subst x
    simp [swap, left, right]
  have movedLeft : follow indices x ≠ i := fun h => atLeft ((fixed_invariant _ _ left _).mp h)
  have movedRight : follow indices x ≠ i+1 := fun h => atRight ((fixed_invariant _ _ right _).mp h)
  simp [swap, atLeft, atRight, movedLeft, movedRight]

private theorem rotated_obstruction (i : Fin n) (middle suffix : List (Fin n))
    (hmid : i ∉ middle) (hsuf : i ∉ suffix)
    (left : follow middle i.val = i.val ∨ follow suffix i.val = i.val)
    (right : follow middle (i.val+1) = i.val+1 ∨ follow suffix (i.val+1) = i.val+1) :
    ∃ (p : Nat → Prop), (∀ x, p (follow (i :: middle ++ i :: suffix) x) ↔ p x) ∧
      ∃ a b : Nat, a ≤ n ∧ b ≤ n ∧ p a ∧ ¬ p b := by
  have hi := i.isLt
  have cycle (x : Nat) :
      follow (i :: middle ++ i :: suffix) x =
        follow suffix (swap i.val (follow middle (swap i.val x))) := by
    change follow (middle ++ i :: suffix) (swap i.val x) = _
    rw [follow_append]
    rfl
  obtain leftM | leftS := left <;> obtain rightM | rightS := right
  · refine ⟨(· ≤ i.val), ?_, i.val, i.val + 1, by omega, by omega, by omega, by omega⟩
    intro x
    change follow (i :: middle ++ i :: suffix) x ≤ i.val ↔ x ≤ i.val
    rw [cycle, follow_commutes_of_fixed middle i.val _ leftM rightM,
      swap_involutive, follow_cut suffix i hsuf, follow_cut middle i hmid]
  · have fixed : follow (i :: middle ++ i :: suffix) (i.val + 1) = i.val + 1 := by
      rw [cycle, show swap i.val (i.val + 1) = i.val by simp [swap], leftM,
        show swap i.val i.val = i.val + 1 by simp [swap], rightS]
    exact ⟨(· = i.val + 1), fixed_invariant _ _ fixed, i.val + 1, i.val,
      by omega, by omega, rfl, by omega⟩
  · have fixed : follow (i :: middle ++ i :: suffix) i.val = i.val := by
      rw [cycle, show swap i.val i.val = i.val + 1 by simp [swap], rightM,
        show swap i.val (i.val + 1) = i.val by simp [swap], leftS]
    exact ⟨(· = i.val), fixed_invariant _ _ fixed, i.val, i.val + 1,
      by omega, by omega, rfl, by omega⟩
  · refine ⟨(fun x => swap i.val x ≤ i.val), ?_, i.val + 1, i.val,
      by omega, by omega, by simp [swap], by simp [swap]⟩
    intro x
    change swap i.val (follow (i :: middle ++ i :: suffix) x) ≤ i.val ↔
      swap i.val x ≤ i.val
    rw [cycle, ← follow_commutes_of_fixed suffix i.val _ leftS rightS,
      swap_involutive, follow_cut suffix i hsuf, follow_cut middle i hmid]

private theorem split_first [DecidableEq α] (a : α) (word : List α) (member : a ∈ word) :
    ∃ before after : List α, word = before ++ a :: after ∧ a ∉ before := by
  induction word with
  | nil => simp at member
  | cons c tail ih =>
    by_cases h : c = a
    · subst c
      exact ⟨[], tail, rfl, by simp⟩
    · have hm := (List.mem_cons.mp member).resolve_left (Ne.symm h)
      obtain ⟨before, after, rfl, missing⟩ := ih hm
      exact ⟨c :: before, after, rfl, by simp [Ne.symm h, missing]⟩

/-- If each endpoint of a doubled generator is fixed by at least one of
the two intervening permutations, the closure has more than one component. -/
theorem cycleCount_ne_one_of_double_arcs_fixed (i : Fin n) (middle suffix : List (Fin n))
    (hmid : i ∉ middle) (hsuf : i ∉ suffix)
    (left : follow middle i.val = i.val ∨ follow suffix i.val = i.val)
    (right : follow middle (i.val+1) = i.val+1 ∨ follow suffix (i.val+1) = i.val+1) :
    cycleCount (i :: middle ++ i :: suffix) ≠ 1 := by
  obtain ⟨predicate, invariant, a, b, ha, hb, yes, no⟩ :=
    rotated_obstruction i middle suffix hmid hsuf left right
  exact no_single_cycle _ predicate invariant ha hb yes no

/-- If neither neighbor of a double generator occurs in both cyclic arcs,
the braid permutation cannot be a single cycle. -/
theorem cycleCount_ne_one_of_double_arcs (i : Fin n) (middle suffix : List (Fin n))
    (hmid : i ∉ middle) (hsuf : i ∉ suffix)
    (left : (∀ j ∈ middle, j.val + 1 ≠ i.val) ∨ ∀ j ∈ suffix, j.val + 1 ≠ i.val)
    (right : (∀ j ∈ middle, j.val ≠ i.val + 1) ∨ ∀ j ∈ suffix, j.val ≠ i.val + 1) :
    cycleCount (i :: middle ++ i :: suffix) ≠ 1 :=
  cycleCount_ne_one_of_double_arcs_fixed i middle suffix hmid hsuf
    (left.imp (fixes_left middle i hmid) (fixes_left suffix i hsuf))
    (right.imp (fixes_right middle i hmid) (fixes_right suffix i hsuf))

/-- In a knot, both cyclic arcs of a doubled boundary generator move
its inner endpoint. -/
theorem double_boundary_arcs_move_inner_endpoint (i : Fin n) (u v : List (Fin n))
    (missingU : i ∉ u) (missingV : i ∉ v)
    (singleCycle : cycleCount (i :: u ++ i :: v) = 1) :
    (i.val = 0 → ∀ arc ∈ [u,v], follow arc (i.val+1) ≠ i.val+1) ∧
    (i.val+1 = n → ∀ arc ∈ [u,v], follow arc i.val ≠ i.val) := by
  have pair {P : List (Fin n) → Prop} (arc : List (Fin n)) (member : arc ∈ [u,v])
      (holds : P arc) : P u ∨ P v := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h
    · exact .inl (h ▸ holds)
    · exact .inr (h ▸ holds)
  constructor
  · intro edge arc member fixed
    have outer := fixes_left u i missingU (fun j _ h => by omega)
    exact cycleCount_ne_one_of_double_arcs_fixed i u v missingU missingV
      (.inl outer) (pair (P := fun w => follow w (i.val+1) = i.val+1) arc member fixed)
      singleCycle
  · intro edge arc member fixed
    have outer := fixes_right u i missingU (fun j _ h => by have := j.isLt; omega)
    exact cycleCount_ne_one_of_double_arcs_fixed i u v missingU missingV
      (pair (P := fun w => follow w i.val = i.val) arc member fixed) (.inl outer)
      singleCycle

private theorem neighbor_misses_arc (i : Fin n) (before middle after : List (Fin n))
    (near : Fin n → Prop) (unique : ∀ a b, near a → near b → a = b)
    (bound : ∀ j, near j → (before ++ i :: (middle ++ i :: after)).count j ≤ 1) :
    (∀ j ∈ middle, ¬ near j) ∨ ∀ j ∈ after ++ before, ¬ near j := by
  classical
  by_cases occurs : ∃ j ∈ middle, near j
  · obtain ⟨j, inMid, adjacent⟩ := occurs
    right
    intro k other adjacent'
    have eq := unique j k adjacent adjacent'
    subst k
    have inSide := List.count_pos_iff.mpr other
    have inCenter := List.count_pos_iff.mpr inMid
    have max := bound j adjacent
    simp only [List.count_append, List.count_cons] at inSide max
    omega
  · left
    exact fun j member adjacent => occurs ⟨j, member, adjacent⟩

/-- If an index occurs exactly twice and its immediate neighbors each occur
at most once, the strand permutation cannot be a single cycle. -/
theorem cycleCount_ne_one_of_isolated_double {indices : List (Fin n)} (i : Fin n)
    (two : indices.count i = 2)
    (isolated : ∀ j : Fin n, j.val + 1 = i.val ∨ j.val = i.val + 1 → indices.count j ≤ 1) :
    cycleCount indices ≠ 1 := by
  have inside : i ∈ indices := List.count_pos_iff.mp (by omega)
  obtain ⟨before, rest, rfl, preMissing⟩ := split_first i indices inside
  have preZero := List.count_eq_zero.mpr preMissing
  have once : rest.count i = 1 := by simpa [preZero] using two
  have second : i ∈ rest := List.count_pos_iff.mp (by omega)
  obtain ⟨middle, after, rfl, midMissing⟩ := split_first i rest second
  have midZero := List.count_eq_zero.mpr midMissing
  have afterZero : after.count i = 0 := by
    simp only [List.count_append, List.count_cons_self, midZero, Nat.zero_add] at once
    omega
  have sideMissing : i ∉ after ++ before := by
    simp [List.count_eq_zero.mp afterZero, preMissing]
  have noLeft : NoLeft i middle ∨ NoLeft i (after ++ before) :=
    neighbor_misses_arc i before middle after (fun j => j.val + 1 = i.val)
      (fun a b ha hb => Fin.ext (by omega)) (fun j h => isolated j (.inl h))
  have noRight : NoRight i middle ∨ NoRight i (after ++ before) :=
    neighbor_misses_arc i before middle after (fun j => j.val = i.val + 1)
      (fun a b ha hb => Fin.ext (by omega)) (fun j h => isolated j (.inr h))
  obtain ⟨predicate, invariant, a, b, ha, hb, yes, no⟩ :=
    rotated_obstruction i middle (after ++ before) midMissing sideMissing
      (noLeft.imp (fixes_left middle i midMissing) (fixes_left _ i sideMissing))
      (noRight.imp (fixes_right middle i midMissing) (fixes_right _ i sideMissing))
  have rotated (x : Nat) : predicate (follow ((i :: middle ++ i :: after) ++ before) x) ↔
      predicate x := by
    simpa only [List.cons_append, List.append_assoc] using invariant x
  exact no_single_cycle_after_rotation before (i :: middle ++ i :: after)
    predicate rotated ha hb yes no

/-- In a knot word, every generator occurring exactly twice has an adjacent
generator that occurs at least twice. -/
theorem repeated_neighbor_of_double (b : Braid) (knot : IsKnot b) (i : Fin b.gaps)
    (double : (b.word.map Crossing.index).count i = 2) :
    ∃ j : Fin b.gaps, (j.val + 1 = i.val ∨ j.val = i.val + 1) ∧
      2 ≤ (b.word.map Crossing.index).count j := by
  apply Classical.byContradiction
  intro none
  apply cycleCount_ne_one_of_isolated_double i double _
    ((componentCount_eq_cycleCount _).symm ▸ knot)
  intro j adjacent
  have no : ¬ 2 ≤ (b.word.map Crossing.index).count j :=
    fun h => none ⟨j, adjacent, h⟩
  omega

private theorem generator_mem_of_isKnot (b : Braid) (knot : IsKnot b) (i : Fin b.gaps) :
    i ∈ b.word.map Crossing.index := by
  apply Classical.byContradiction
  intro missing
  have count : cycleCount (b.word.map Crossing.index) = 1 :=
    (componentCount_eq_cycleCount _).symm ▸ knot
  have hi := i.isLt
  exact no_single_cycle _ (· ≤ i.val) (follow_cut _ i missing)
    (a := i.val) (b := i.val + 1) (by omega) (by omega) (by omega) (by omega) count

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, ih.map Fin.succ (fun a b ne => show a.succ ≠ b.succ from fun h => ?_)⟩
    · intro member
      obtain ⟨i, _, eq⟩ := List.mem_map.mp member
      exact Fin.succ_ne_zero i eq
    · have hval := congrArg Fin.val h
      exact ne (Fin.ext (by simpa using hval))

private theorem exists_permutation_append {base word : List α}
    (nodup : base.Nodup) (cover : base ⊆ word) :
    ∃ extra : List α, word.Perm (base ++ extra) := by
  induction base generalizing word with
  | nil => exact ⟨word, List.Perm.refl _⟩
  | cons a rest ih =>
    obtain ⟨notMem, nd⟩ := List.nodup_cons.mp nodup
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (cover (List.mem_cons_self (a := a)))
    have sub : rest ⊆ pre ++ post := by
      intro i hi
      have old := cover (List.mem_cons_of_mem _ hi)
      simp only [List.mem_append, List.mem_cons] at old ⊢
      exact old.elim Or.inl (fun h => .inr (h.resolve_left fun he => notMem (he ▸ hi)))
    obtain ⟨extra, p⟩ := ih nd sub
    exact ⟨extra, List.perm_middle.trans (p.cons a)⟩

/-- Split the generator counts of a knot word into one occurrence per gap
and a list of excess indices. -/
private theorem extra_indices (b : Braid) (knot : IsKnot b) :
    ∃ extra : List (Fin b.gaps), b.word.length = b.gaps + extra.length ∧
      ∀ k, (b.word.map Crossing.index).count k = 1 + extra.count k := by
  let base := List.finRange b.gaps
  have nodup : base.Nodup := finRange_nodup _
  have covered : base ⊆ b.word.map Crossing.index := fun {i} _ => generator_mem_of_isKnot b knot i
  obtain ⟨extra, p⟩ := exists_permutation_append nodup covered
  refine ⟨extra, by simpa only [base, List.length_map, List.length_append, List.length_finRange]
    using p.length_eq, fun k => ?_⟩
  have h := p.count_eq k
  rw [List.count_append, nodup.count_of_mem (List.mem_finRange k)] at h
  exact h

/-- The generator counts of a knot word without singleton generators
are two occurrences per gap plus a list of the remaining indices. -/
theorem extra_indices_after_two (b : Braid) (knot : IsKnot b)
    (noSingleton : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≠ 1) :
    ∃ residual : List (Fin b.gaps), b.word.length = 2*b.gaps+residual.length ∧
      ∀ i, (b.word.map Crossing.index).count i = 2 + residual.count i := by
  obtain ⟨extra, length, counts⟩ := extra_indices b knot
  have sub : List.finRange b.gaps ⊆ extra := by
    intro i _
    have neq := noSingleton i
    rw [counts i] at neq
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨residual, perm⟩ := exists_permutation_append (finRange_nodup b.gaps) sub
  have size := perm.length_eq
  simp only [List.length_append, List.length_finRange] at size
  refine ⟨residual,by omega,?_⟩
  intro i
  have extraCount := perm.count_eq i
  rw [List.count_append, (finRange_nodup _).count_of_mem (List.mem_finRange i)] at extraCount
  have wordCount := counts i
  omega

/-- In a knot braid with no singleton generator, there are at least
two crossings per gap. -/
theorem length_ge_twice_gaps_of_no_singletons (b : Braid) (knot : IsKnot b)
    (noSingleton : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≠ 1) :
    2*b.gaps ≤ b.word.length := by
  obtain ⟨_, length, _⟩ := extra_indices_after_two b knot noSingleton
  omega

/-- A knot word cannot have just one crossing above the minimum. -/
theorem knot_length_ne_gaps_add_one (b : Braid) (knot : IsKnot b) :
    b.word.length ≠ b.gaps + 1 := by
  intro length
  obtain ⟨extra, total, counts⟩ := extra_indices b knot
  have one : extra.length = 1 := by omega
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp one
  have two : (b.word.map Crossing.index).count i = 2 := by simpa using counts i
  obtain ⟨j, adjacent, twice⟩ := repeated_neighbor_of_double b knot i two
  have ne : i ≠ j := by
    intro he
    subst j
    omega
  have singleton : (b.word.map Crossing.index).count j = 1 := by simpa [ne] using counts j
  omega

/-- Two crossings above the minimum give either one triple occurrence or
two double occurrences at adjacent generators. All other generators occur once. -/
theorem multiplicities_of_knot_length_gaps_add_two (b : Braid) (knot : IsKnot b)
    (length : b.word.length = b.gaps + 2) :
    let count := (b.word.map Crossing.index).count
    (∃ i : Fin b.gaps, ∀ k, count k = if k = i then 3 else 1) ∨
    (∃ i j : Fin b.gaps, (j.val + 1 = i.val ∨ j.val = i.val + 1) ∧
      ∀ k, count k = if k = i ∨ k = j then 2 else 1) := by
  let indices := b.word.map Crossing.index
  obtain ⟨extra, total, counts⟩ := extra_indices b knot
  have extraLen : extra.length = 2 := by omega
  match extra with
  | [] => simp at extraLen
  | i :: tail =>
    have len : tail.length = 1 := by simpa using extraLen
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp len
    change (∃ i, ∀ k, indices.count k = if k = i then 3 else 1) ∨
      (∃ i j, (j.val + 1 = i.val ∨ j.val = i.val + 1) ∧
        ∀ k, indices.count k = if k = i ∨ k = j then 2 else 1)
    by_cases same : i = j
    · subst j
      refine .inl ⟨i, fun k => ?_⟩
      by_cases h : k = i
      · subst k
        simpa using counts i
      · simpa [h, Ne.symm h] using counts k
    · have two : indices.count i = 2 := by simpa [Ne.symm same] using counts i
      obtain ⟨k, adjacent, twice⟩ := repeated_neighbor_of_double b knot i two
      have ki : k ≠ i := by
        intro h
        subst k
        omega
      have kj : k = j := by
        by_cases h : k = j
        · exact h
        · have one : indices.count k = 1 := by simpa [Ne.symm ki, Ne.symm h] using counts k
          change 2 ≤ indices.count k at twice
          omega
      subst k
      refine .inr ⟨i, j, adjacent, fun k => ?_⟩
      by_cases hi : k = i
      · subst k
        simpa using two
      by_cases hj : k = j
      · subst k
        simpa [same] using counts j
      · simpa [hi, hj, Ne.symm hi, Ne.symm hj] using counts k

end Jones.GeneratorRepetition
