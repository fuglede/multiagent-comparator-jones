import Proofs.SixExcessCoreOrders
import Proofs.UnsignedCycleReplay

/-! The unsigned six-excess core is covered by assembly from
neighboring traces and the one or two excess generator occurrences. -/

namespace Jones.OverlapPartition

open AdjacentProjection

private def cycleList (w : List α) (cut : Nat) : List α :=
  w.drop cut ++ w.take cut

/-- All linear traces obtained by cutting the listed cyclic orders. -/
def linearTraceOrders (lower upper : Nat) : List (List Bool) :=
  ((sixExcessTraceOrders lower upper).flatMap fun w =>
    (List.range w.length).map (cycleList w)).eraseDups

private theorem linear_trace_cover (w : List Bool) (lower upper cut : Nat)
    (member : cycleList w cut ∈ sixExcessTraceOrders lower upper)
    (nonempty : 0 < w.length) :
    w ∈ linearTraceOrders lower upper := by
  apply List.mem_eraseDups.mpr
  apply List.mem_flatMap.mpr
  refine ⟨cycleList w cut,member,?_⟩
  have len : (cycleList w cut).length = w.length := by
    simp [cycleList,List.length_take]
    omega
  by_cases zero : cut = 0
  · subst cut
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by rw [len]; exact nonempty),by simp [cycleList]⟩
  · have less : w.length-cut < (cycleList w cut).length := by omega
    refine List.mem_map.mpr ⟨w.length-cut,List.mem_range.mpr less,?_⟩
    change (w.drop cut ++ w.take cut).drop (w.length-cut) ++
      (w.drop cut ++ w.take cut).take (w.length-cut) = w
    rw [← List.length_drop,List.drop_left,List.take_left,List.take_append_drop]

/-- The extra generator occurrences beyond two at each gap. -/
def coreResiduals : Nat → List (List Nat)
  | 4 => (List.range 4).flatMap fun i => ((List.range 4).filter (i ≤ ·)).map fun j => [i,j]
  | 5 => (List.range 5).map fun i => [i]
  | _ => []

private def coreCount (extra : List Nat) (i : Nat) : Nat := 2 + extra.count i

private def allowedTrace (extra : List Nat) (k : Nat) : List (List Bool) :=
  linearTraceOrders (coreCount extra (k-1)) (coreCount extra k)

private theorem map_val_count {n : Nat} (xs : List (Fin n)) (i : Fin n) :
    (xs.map Fin.val).count i.val = xs.count i := by
  simp only [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro c _
  simpa only [Function.comp_apply,beq_iff_eq] using (Fin.ext_iff (a := c) (b := i)).symm

private theorem residual_cover (b : Braid) (knot : IsKnot b)
    (width : 4 ≤ b.gaps ∧ b.gaps ≤ 5) (length : b.word.length = b.gaps+6)
    (repeated : ∀ i : Fin b.gaps, 2 ≤ (b.word.map Crossing.index).count i) :
    ∃ extra ∈ coreResiduals b.gaps, ∀ i < b.gaps, (unsigned b.word).count i = coreCount extra i := by
  rcases six_excess_core_multiplicities b knot width length repeated with
    ⟨five,q,counts⟩ | ⟨four,q,r,counts⟩
  · have member : [q.val] ∈ coreResiduals b.gaps := by
      rw [congrArg coreResiduals five]
      exact List.mem_map_of_mem (List.mem_range.mpr (by simpa only [five] using q.isLt))
    refine ⟨[q.val],member,fun i hi => ?_⟩
    let j : Fin b.gaps := ⟨i,hi⟩
    change (unsigned b.word).count j.val = coreCount [q.val] j.val
    have eq := map_val_count [q] j
    simp only [List.map_cons,List.map_nil] at eq
    rw [count_unsigned,counts j,coreCount,eq]
    by_cases same : j = q
    · simp [same]
    · simp [same,Ne.symm same]
  · have countHelper (j : Fin b.gaps) :
        (unsigned b.word).count j.val = coreCount [q.val,r.val] j.val := by
      have eq := map_val_count [q,r] j
      simp only [List.map_cons,List.map_nil] at eq
      rw [count_unsigned,counts j,coreCount,eq]
      rw [show [q,r] = [q] ++ [r] from rfl,List.count_append]
      have one (p : Fin b.gaps) : ([p] : List (Fin b.gaps)).count j = if j = p then 1 else 0 := by
        by_cases same : j = p
        · simp [same]
        · simp [same,Ne.symm same]
      rw [one q,one r,Nat.add_assoc]
    have member (p s : Fin b.gaps) (ordered : p.val ≤ s.val) :
        [p.val,s.val] ∈ coreResiduals b.gaps := by
      rw [congrArg coreResiduals four]
      exact List.mem_flatMap.mpr ⟨p.val,List.mem_range.mpr (by simpa only [four] using p.isLt),
        List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr (by simpa only [four] using s.isLt),
          decide_eq_true ordered⟩)⟩
    by_cases sorted : q.val ≤ r.val
    · exact ⟨[q.val,r.val],member q r sorted,fun i hi => countHelper ⟨i,hi⟩⟩
    · refine ⟨[r.val,q.val],member r q (by omega),fun i hi => ?_⟩
      rw [countHelper (⟨i,hi⟩ : Fin b.gaps)]
      simp only [coreCount]
      rw [← (List.Perm.swap q.val r.val []).count_eq i]

/-- The unsigned core words assembled from a fixed multiplicity
profile, filtered by the knot-closure cycle count. -/
def assembledCoreWords (n : Nat) (extra : List Nat) : List (List Nat) :=
  (assembleWords (coreCount extra) (allowedTrace extra) n).filter
    (fun w => ClosurePermutation.cycleCount (decodeIndices n w) = 1)

private theorem decoded_of_signed (w : BraidWord n) :
    decodeIndices n (unsigned w) = w.map Crossing.index := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have step : decodeIndices n (unsigned (c :: w)) = c.index :: decodeIndices n (unsigned w) := by
      simp [decodeIndices,unsigned,c.index.isLt]
    rw [step,List.map_cons,ih]

/-- Assembly covers the unsigned core without enumerating arbitrary
permutations of its crossings. Its lift keeps all the signed crossings. -/
theorem six_excess_assembly_cover (b : Braid) (knot : IsKnot b)
    (width : 4 ≤ b.gaps ∧ b.gaps ≤ 5) (length : b.word.length = b.gaps+6)
    (repeated : ∀ i : Fin b.gaps, 2 ≤ (b.word.map Crossing.index).count i)
    (ordered : ∀ (split : Nat) (inside : 0 < split ∧ split < b.gaps),
      ∃ cut : Nat, let trace := adjacentTrace split b.word
        trace.drop cut ++ trace.take cut ∈ sixExcessTraceOrders
          ((b.word.map Crossing.index).count ⟨split-1,by omega⟩)
          ((b.word.map Crossing.index).count ⟨split,inside.2⟩)) :
    ∃ extra ∈ coreResiduals b.gaps, ∃ word : BraidWord b.gaps,
      unsigned word ∈ assembledCoreWords b.gaps extra ∧ word.Perm b.word ∧
      SignedArtin.Equivalent b.word word := by
  obtain ⟨extra,profile,counts⟩ := residual_cover b knot width length repeated
  have inRange : ∀ i ∈ unsigned b.word, i < b.gaps := by
    intro i member
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
    exact c.index.isLt
  have traces (k : Nat) (positive : 0 < k) (inside : k < b.gaps) :
      unsignedAdjacentTrace k (unsigned b.word) ∈ allowedTrace extra k := by
    obtain ⟨cut,member⟩ := ordered k ⟨positive,inside⟩
    let trace := adjacentTrace k b.word
    have low : (b.word.map Crossing.index).count ⟨k-1,by omega⟩ = coreCount extra (k-1) :=
      (count_unsigned b.word ⟨k-1,by omega⟩).symm.trans (counts _ (by omega))
    have high : (b.word.map Crossing.index).count ⟨k,inside⟩ = coreCount extra k :=
      (count_unsigned b.word ⟨k,inside⟩).symm.trans (counts _ inside)
    change cycleList trace cut ∈ sixExcessTraceOrders _ _ at member
    rw [low,high] at member
    have nonempty : 0 < trace.length := by
      have count := adjacentTrace_count k b.word ⟨k,inside⟩ true rfl
      have positive := repeated ⟨k,inside⟩
      by_cases empty : trace = []
      · change trace.count true = _ at count
        rw [empty,List.count_nil] at count
        omega
      · exact List.length_pos_iff.mpr empty
    rw [unsigned,← adjacentTrace_eq_unsigned]
    exact linear_trace_cover trace _ _ cut member nonempty
  obtain ⟨order,listed,valid,orderCounts,traceEq⟩ :=
    assembly_cover (coreCount extra) (allowedTrace extra) b.gaps (unsigned b.word) inRange counts traces
  obtain ⟨w,code,perm,move⟩ := lift_unsigned_word b.word order valid
    (fun i hi => (orderCounts i hi).trans (counts i hi).symm) traceEq
  have transported : IsKnot ⟨b.gaps,w⟩ := SingletonCut.isKnot_of_markov move.markov knot
  have closure : ClosurePermutation.cycleCount (decodeIndices b.gaps order) = 1 := by
    rw [← code,decoded_of_signed,← ClosurePermutation.componentCount_eq_cycleCount]
    exact transported
  exact ⟨extra,profile,w,code.symm ▸ List.mem_filter.mpr ⟨listed,decide_eq_true closure⟩,perm,move⟩

end Jones.OverlapPartition
