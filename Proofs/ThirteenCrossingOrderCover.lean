import Proofs.ThirteenCrossingReduction
import Proofs.TwelveCrossingDetection

/-! A finite unsigned cover for the normal thirteen-crossing cores. -/

namespace Jones.ThirteenCrossing

open AdjacentProjection OverlapPartition

private def countAt (p : List Nat) (i : Nat) : Nat := p[i]?.getD 0

/-- Assemble the adjacent projections compatible with a multiplicity profile. -/
def ordersFor (n : Nat) (p : List Nat) : List (List Nat) :=
  (assembleWords (countAt p) (fun k => TwelveCrossing.unseparatedTraceOrders
    (countAt p (k-1)) (countAt p k)) n).filter fun r =>
      ClosurePermutation.cycleCount (decodeIndices n r) == 1 &&
        symmetryMinimum n r && reversalMinimum n r

/-- Unsigned normal orders with at least two crossings for each generator. -/
def unsignedOrders (n excess : Nat) : List (List Nat) :=
  (TwelveCrossing.multiplicityProfiles n excess).flatMap (ordersFor n)

theorem member_unsignedOrders (w : BraidWord n) (extra : List (Fin n)) (size : extra.length = excess)
    (counts : ∀ i, (w.map Crossing.index).count i = 2 + extra.count i)
    (normal : IsNormal w) (knot : IsKnot ⟨n,w⟩)
    (symmetry : symmetryMinimum n (unsigned w) = true)
    (reversal : reversalMinimum n (unsigned w) = true)
    (unseparated : ∀ cut, 0 < cut ∧ cut < n → ¬ SeparatedAt cut w) :
    unsigned w ∈ unsignedOrders n excess := by
  let p := TwelveCrossing.profileFor extra
  have count (i : Nat) (valid : i < n) :
      (unsigned w).count i = countAt p i :=
    (count_unsigned w ⟨i,valid⟩).trans
      ((counts ⟨i,valid⟩).trans (TwelveCrossing.profileFor_get extra ⟨i,valid⟩).symm)
  have projection (k : Nat) (positive : 0 < k) (inside : k < n) :
      unsignedAdjacentTrace k (unsigned w) ∈
        TwelveCrossing.unseparatedTraceOrders (countAt p (k-1)) (countAt p k) :=
    TwelveCrossing.unseparatedTraceOrders_member w k ⟨positive,inside⟩ _ _
      ((count_unsigned w ⟨k-1,by omega⟩).symm.trans (count (k-1) (by omega)))
      ((count_unsigned w ⟨k,inside⟩).symm.trans (count k inside))
      (unseparated k ⟨positive,inside⟩)
  have assembled := normalOrder_mem_assemble n (unsigned w) (countAt p) _ count projection
  change normalOrder n (unsigned w) = unsigned w at normal
  rw [normal] at assembled
  have connected : ClosurePermutation.cycleCount (decodeIndices n (unsigned w)) = 1 := by
    rw [TwelveCrossing.decode_unsigned, ← ClosurePermutation.componentCount_eq_cycleCount]
    exact knot
  exact List.mem_flatMap.mpr ⟨p, TwelveCrossing.mem_multiplicityProfiles extra size,
    List.mem_filter.mpr ⟨assembled, by simp only [connected, beq_self_eq_true, symmetry, reversal, Bool.and_self]⟩⟩

/-- Replace a thirteen-crossing candidate by a word in the finite unsigned
cover, preserving the conditions for the remaining signed check. -/
theorem reduce_thirteen_to_unsigned_orders
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ a : Braid, (a.gaps = 3 ∨ a.gaps = 5) ∧ a.word.length = 13 ∧
      unsigned a.word ∈ unsignedOrders a.gaps (13-2*a.gaps) ∧ IsLeastNormal a.word ∧
      IsKnot a ∧ jonesCoefficient a = oneCoefficient ∧ ShortBoundarySigns a ∧
      (IsUnknot b ↔ IsUnknot a) := by
  rcases reduce_thirteen_to_normal_core TwelveCrossing.detects_for_word_length_le_twelve
      b length knot unit with done |
    ⟨a,exactSize,width,normal,least,symmetry,reversal,aKnot,aUnit,equiv,ends,joined,extra,size,counts⟩
  · exact .inl done
  · exact .inr ⟨a,width,exactSize,
      member_unsignedOrders a.word extra size counts normal aKnot symmetry reversal joined,
      least,aKnot,aUnit,ends,equiv⟩

private def profileTraces (p : List Nat) (k : Nat) : List (List Bool) :=
  TwelveCrossing.unseparatedTraceOrders (countAt p (k-1)) (countAt p k)

/-- Assemble just the leading gaps before splitting their words into batches. -/
def profileSeeds (p : List Nat) (start : Nat) : List (List Nat) :=
  assembleWords (countAt p) (profileTraces p) start

private def extendSeeds (allowed : Nat → List (List Bool)) (start : Nat)
    (seeds : List (List Nat)) : Nat → List (List Nat)
  | 0 => seeds
  | steps+1 => (extendSeeds allowed start seeds steps).flatMap fun w =>
      (allowed (start+steps)).map (extendTrace (start+steps-1) w)

private theorem extendSeeds_from_assembly (counts : Nat → Nat) (allowed : Nat → List (List Bool))
    (start steps : Nat) (positive : 0 < start) :
    extendSeeds allowed start (assembleWords counts allowed start) steps =
      assembleWords counts allowed (start+steps) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [extendSeeds, ih, show start+(steps+1) = (start+steps-1)+2 by omega, assembleWords]
    rw [show (start+steps-1)+1 = start+steps by omega]

private theorem extendSeeds_append (allowed : Nat → List (List Bool)) (start : Nat)
    (left right : List (List Nat)) (steps : Nat) :
    extendSeeds allowed start (left ++ right) steps =
      extendSeeds allowed start left steps ++ extendSeeds allowed start right steps := by
  induction steps with
  | zero => rfl
  | succ steps ih => simp only [extendSeeds,ih,List.flatMap_append]

/-- Complete a batch of seed words and apply the closure and symmetry checks. -/
def ordersFromSeeds (n start : Nat) (p : List Nat) (seeds : List (List Nat)) : List (List Nat) :=
  (extendSeeds (profileTraces p) start seeds (n-start)).filter fun r =>
    ClosurePermutation.cycleCount (decodeIndices n r) == 1 &&
      symmetryMinimumByPrefix n r && reversalMinimumByPrefix n r

@[simp] theorem ordersFromSeeds_nil (n start : Nat) (p : List Nat) :
    ordersFromSeeds n start p [] = [] := by
  have empty (steps : Nat) : extendSeeds (profileTraces p) start [] steps = [] := by
    induction steps with
    | zero => rfl
    | succ steps ih => simp only [extendSeeds,ih,List.flatMap_nil]
  simp [ordersFromSeeds,empty]

theorem ordersFromSeeds_append (n start : Nat) (p : List Nat) (left right : List (List Nat)) :
    ordersFromSeeds n start p (left ++ right) =
      ordersFromSeeds n start p left ++ ordersFromSeeds n start p right := by
  simp only [ordersFromSeeds,extendSeeds_append,List.filter_append]

theorem ordersFor_eq_ordersFromSeeds (n start : Nat) (p : List Nat)
    (positive : 0 < start) (within : start ≤ n) :
    ordersFor n p = ordersFromSeeds n start p (profileSeeds p start) := by
  unfold ordersFromSeeds profileSeeds
  rw [extendSeeds_from_assembly _ _ _ _ positive, Nat.add_sub_of_le within]
  unfold ordersFor
  apply List.filter_congr
  intro r member
  have bounded := assembleWords_bounded (countAt p) (profileTraces p) n member
  rw [symmetryMinimumByPrefix_eq n r bounded,reversalMinimumByPrefix_eq n r bounded]

private def hasMaximalFirstRun (seed : List Nat) : Bool :=
  initialZeroRunIsMaximal (unsignedAdjacentTrace 1 seed)

/-- Choose seed words whose first adjacent projection has a maximal
leading run of the leftmost generator. -/
def maximalRunSeeds (p : List Nat) (start : Nat) : List (List Nat) :=
  (profileSeeds p start).filter hasMaximalFirstRun

private theorem firstTrace_of_extendedSingleton (allowed : Nat → List (List Bool))
    (start : Nat) (width : 2 ≤ start) (seed : List Nat) (steps : Nat)
    {w : List Nat} (listed : w ∈ extendSeeds allowed start [seed] steps) :
    unsignedAdjacentTrace 1 w = unsignedAdjacentTrace 1 seed := by
  induction steps generalizing w with
  | zero => obtain rfl := List.mem_singleton.mp listed; rfl
  | succ steps ih =>
    obtain ⟨stem,member,ways⟩ := List.mem_flatMap.mp listed
    obtain ⟨trace,_,rfl⟩ := List.mem_map.mp ways
    rw [adjacentTrace_extend_below _ 1 (by omega), ih member]

private theorem noOrders_of_shortRun (n start : Nat) (p : List Nat) (width : 2 ≤ start)
    (within : start ≤ n) (seed : List Nat) (short : hasMaximalFirstRun seed = false) :
    ordersFromSeeds n start p [seed] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨listed,accepted⟩ := List.mem_filter.mp hq
  simp only [Bool.and_eq_true] at accepted
  have longest := firstTraceHasMaximalRun_of_symmetryMinimumByPrefix n (by omega) q accepted.1.2
  rw [firstTrace_of_extendedSingleton (profileTraces p) start width seed _ listed] at longest
  exact Bool.noConfusion (short.symm.trans longest)

private theorem ordersFromSeeds_filter_maximalRun (n start : Nat) (p : List Nat)
    (width : 2 ≤ start) (within : start ≤ n) (seeds : List (List Nat)) :
    ordersFromSeeds n start p seeds = ordersFromSeeds n start p (seeds.filter hasMaximalFirstRun) := by
  induction seeds with
  | nil => rfl
  | cons seed rest ih =>
    rw [show seed :: rest = [seed] ++ rest from rfl,ordersFromSeeds_append,ih]
    cases accepted : hasMaximalFirstRun seed
    · simp [noOrders_of_shortRun n start p width within seed accepted,accepted]
    · rw [List.filter_append,List.filter_cons,List.filter_nil,accepted]
      simp only [ite_true,ordersFromSeeds_append]

theorem ordersFor_eq_maximalRunSeeds (n start : Nat) (p : List Nat)
    (width : 2 ≤ start) (within : start ≤ n) :
    ordersFor n p = ordersFromSeeds n start p (maximalRunSeeds p start) := by
  rw [ordersFor_eq_ordersFromSeeds n start p (by omega) within]
  exact ordersFromSeeds_filter_maximalRun n start p width within (profileSeeds p start)

/-- Compare the count on the rightmost gap with the longest run the
left edge can support before its first projection becomes separated. -/
def reflectionProfilePass (n : Nat) (p : List Nat) : Bool :=
  if 2 ≤ n ∧ 0 < countAt p 0 ∧ 0 < countAt p (n-2) then
    decide (countAt p (n-1) ≤ countAt p (n-2) * (countAt p 0-1))
  else true

theorem reflectionProfilePass_of_order (n : Nat) (p : List Nat) (w : List Nat)
    (listed : w ∈ ordersFor n p) : reflectionProfilePass n p = true := by
  unfold reflectionProfilePass
  split
  next preconditions =>
    obtain ⟨width,left,neighbor⟩ := preconditions
    obtain ⟨assembled,accepted⟩ := List.mem_filter.mp listed
    simp only [Bool.and_eq_true] at accepted
    have sized (k : Nat) (_positive : 0 < k) (bits : List Bool) (member : bits ∈ profileTraces p k) :
        bits.count false = countAt p (k-1) ∧ bits.count true = countAt p k :=
      TwelveCrossing.unseparatedTraceOrders_counts member
    obtain ⟨counts,traces⟩ := assembly_counts_and_traces (countAt p) (profileTraces p) sized n assembled
    let first := unsignedAdjacentTrace 1 w
    have hasZero : 0 < first.count false := by
      rw [(adjacentTrace_counts 0 w).1,counts 0 (by omega)]
      exact left
    have unsorted : ¬ first.Pairwise (fun a b => a = false ∨ b = true) :=
      TwelveCrossing.unseparatedTraceOrders_not_sorted (traces 1 (by omega) (by omega))
        (List.length_pos_of_mem (List.count_pos_iff.mp hasZero))
    have leading := leadingZeros_lt_of_unsorted_firstTrace w unsorted
    have bound := reflectionCountBound_of_symmetryMinimum n width w
      (assembleWords_bounded (countAt p) (profileTraces p) n assembled)
      (by rwa [counts (n-2) (by omega)]) accepted.1.2
    rw [counts (n-1) (by omega),counts (n-2) (by omega)] at bound
    rw [counts 0 (by omega)] at leading
    exact decide_eq_true (Nat.le_trans bound (Nat.mul_le_mul_left _ (by omega)))
  next _ => rfl

theorem ordersFor_eq_nil_of_reflectionProfile (n : Nat) (p : List Nat)
    (rejected : reflectionProfilePass n p = false) : ordersFor n p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w listed
  exact Bool.noConfusion (rejected.symm.trans (reflectionProfilePass_of_order n p w listed))

end Jones.ThirteenCrossing
