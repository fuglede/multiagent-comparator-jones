import Proofs.SixExcessSeparated

/-!
# Adjacent cyclic orders at six excess crossings

After the separated cases have been removed, neighboring generators
have one of a short list of cyclic orders. The table covers all
multiplicities that can occur at the remaining widths.
-/

namespace Jones.OverlapPartition

/-- Representatives up to rotation for the nonseparated adjacent
traces, indexed by the lower and upper generator multiplicities. -/
def sixExcessTraceOrders : Nat → Nat → List (List Bool)
  | 2, 2 => [[false,true,false,true]]
  | 2, 3 => [[false,true,false,true,true]]
  | 3, 2 => [[false,false,true,false,true]]
  | 2, 4 => [[false,true,false,true,true,true],[false,true,true,false,true,true]]
  | 4, 2 => [[false,false,false,true,false,true],[false,false,true,false,false,true]]
  | 3, 3 => [[false,false,true,false,true,true],[false,false,true,true,false,true],
      [false,true,false,true,false,true]]
  | _, _ => []

private def binaryWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (binaryWords n).flatMap fun w => [false :: w,true :: w]

private theorem mem_binaryWords (w : List Bool) : w ∈ binaryWords w.length := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons b tail ih =>
    apply List.mem_flatMap.mpr
    exact ⟨tail,ih,by cases b <;> simp⟩

private def traceCut (w : List Bool) (cut : Nat) : List Bool := w.drop cut ++ w.take cut

private def covered (w : List Bool) : Bool :=
  if 2 ≤ w.count false ∧ 2 ≤ w.count true then
    (List.range w.length).any fun cut =>
      let r := traceCut w cut
      r == List.replicate (w.count false) false ++ List.replicate (w.count true) true ||
        (sixExcessTraceOrders (w.count false) (w.count true)).contains r
  else true

private theorem cover_small (n : Nat) (lower : 4 ≤ n) (upper : n ≤ 6) :
    (binaryWords n).all covered = true := by
  have widths : n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases widths with rfl | rfl | rfl <;> decide +kernel

private theorem count_length (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b _ ih => cases b <;> simp <;> omega

private theorem sorted_blocks (lo hi : Nat) :
    (List.replicate lo false ++ List.replicate hi true).Pairwise (fun a b => a = false ∨ b = true) := by
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j _ ib jb
    simp
  · apply List.pairwise_iff_getElem.mpr
    intro i j _ ib jb
    simp
  · intro a ha b _
    exact .inl (List.eq_of_mem_replicate ha)

/-- For a nonseparated adjacent pair with two or more crossings at each
generator and at most six total, its trace is a rotation of one of
the listed orders. -/
theorem six_excess_trace_order (split : Nat) (w : BraidWord n) (inside : 0 < split ∧ split < n)
    (low : 2 ≤ (w.map Crossing.index).count ⟨split-1,by omega⟩)
    (high : 2 ≤ (w.map Crossing.index).count ⟨split,inside.2⟩)
    (total : (w.map Crossing.index).count ⟨split-1,by omega⟩ +
      (w.map Crossing.index).count ⟨split,inside.2⟩ ≤ 6)
    (joined : ¬ SeparatedAt split w) :
    ∃ cut : Nat, let trace := adjacentTrace split w
      trace.drop cut ++ trace.take cut ∈
        sixExcessTraceOrders ((w.map Crossing.index).count ⟨split-1,by omega⟩)
          ((w.map Crossing.index).count ⟨split,inside.2⟩) := by
  let trace := adjacentTrace split w
  have lo : trace.count false = (w.map Crossing.index).count ⟨split-1,by omega⟩ :=
    adjacentTrace_count _ _ _ _ (by change split-1+1 = split; omega)
  have hi : trace.count true = (w.map Crossing.index).count ⟨split,inside.2⟩ :=
    adjacentTrace_count _ _ _ _ rfl
  have size := count_length trace
  have valid := List.all_eq_true.mp (cover_small trace.length (by omega) (by omega))
    trace (mem_binaryWords trace)
  have counts : 2 ≤ trace.count false ∧ 2 ≤ trace.count true := ⟨lo ▸ low,hi ▸ high⟩
  simp only [covered,counts] at valid
  obtain ⟨cut,_,rotated⟩ := List.any_eq_true.mp valid
  simp only [Bool.or_eq_true,beq_iff_eq] at rotated
  rcases rotated with sorted | listed
  · exact False.elim (joined ((separated_iff_trace_order _ _).mpr ⟨cut,by
      change (traceCut trace cut).Pairwise _
      rw [sorted]
      exact sorted_blocks _ _⟩))
  · have member := List.contains_iff_mem.mp listed
    refine ⟨cut,?_⟩
    rw [lo,hi] at member
    exact member

private theorem pair_count_le {α : Type} [DecidableEq α] (w : List α) (i j : α) (different : i ≠ j) :
    w.count i + w.count j ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih =>
    by_cases xi : x = i
    · subst x
      simp [different] at *
      omega
    · by_cases xj : x = j
      · subst x
        simp [different.symm] at *
        omega
      · simp [List.count_cons,beq_eq_false_iff_ne.mpr xi,beq_eq_false_iff_ne.mpr xj]
        omega

/-- The nonseparated six-excess core has a listed cyclic order on
every adjacent pair. -/
theorem trace_orders_of_six_excess_core (b : Braid) (knot : IsKnot b)
    (width : 4 ≤ b.gaps) (length : b.word.length ≤ b.gaps+6)
    (repeated : ∀ i : Fin b.gaps, 2 ≤ (b.word.map Crossing.index).count i)
    (split : Nat) (inside : 0 < split ∧ split < b.gaps) (joined : ¬ SeparatedAt split b.word) :
    ∃ cut : Nat, let trace := adjacentTrace split b.word
      trace.drop cut ++ trace.take cut ∈
        sixExcessTraceOrders ((b.word.map Crossing.index).count ⟨split-1,by omega⟩)
          ((b.word.map Crossing.index).count ⟨split,inside.2⟩) := by
  obtain ⟨extra,letters,counts⟩ := GeneratorRepetition.extra_indices_after_two b knot
    (fun i once => by have twice := repeated i; omega)
  let i : Fin b.gaps := ⟨split-1,by omega⟩
  let j : Fin b.gaps := ⟨split,inside.2⟩
  have different : i ≠ j := by
    intro eq
    have v := congrArg Fin.val eq
    change split-1 = split at v
    omega
  have bound := pair_count_le extra i j different
  have total : (b.word.map Crossing.index).count i + (b.word.map Crossing.index).count j ≤ 6 := by
    rw [counts i,counts j]
    omega
  exact six_excess_trace_order split b.word inside (repeated i) (repeated j) total joined

end Jones.OverlapPartition
