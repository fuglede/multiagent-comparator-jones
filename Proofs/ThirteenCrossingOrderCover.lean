import Proofs.ThirteenCrossingReduction
import Proofs.TwelveCrossingDetection
import Proofs.ClosureOrbitTest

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

private theorem profileTraces_sizes (p : List Nat) (k : Nat) (_positive : 0 < k)
    (bits : List Bool) (member : bits ∈ profileTraces p k) :
    bits.count false = countAt p (k-1) ∧ bits.count true = countAt p k :=
  TwelveCrossing.unseparatedTraceOrders_counts member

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

private def seedOrderCheck (n : Nat) (w : List Nat) : Bool :=
  ClosurePermutation.orbitCycleTest (decodeIndices n w) &&
    symmetryMinimumByPrefix n w && reversalMinimumByPrefix n w

/-- Complete a batch of seed words and apply the closure and symmetry checks. -/
def ordersFromSeeds (n start : Nat) (p : List Nat) (seeds : List (List Nat)) : List (List Nat) :=
  (extendSeeds (profileTraces p) start seeds (n-start)).filter (seedOrderCheck n)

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
  rw [seedOrderCheck,ClosurePermutation.orbitCycleTest_eq,
    symmetryMinimumByPrefix_eq n r bounded,reversalMinimumByPrefix_eq n r bounded]
  have compareOne (k : Nat) : decide (k = 1) = (k == 1) :=
    Bool.eq_iff_iff.mpr (by simp)
  rw [compareOne]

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
  simp only [seedOrderCheck, Bool.and_eq_true] at accepted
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

/-- The permitted adjacent traces at the last generator of a profile. -/
def lastProjectionTraces (n : Nat) (p : List Nat) : List (List Bool) :=
  profileTraces p (n-1)

/-- Reject incompatible boundary runs before inserting the last generator. -/
def ordersFromLastTraceTable (n : Nat) (traces : List (List Bool)) (seeds : List (List Nat)) :
    List (List Nat) :=
  (seeds.flatMap fun stem =>
    (traces.filter (reflectedRunsFit (unsignedAdjacentTrace 1 stem))).map
      (extendTrace (n-2) stem)).filter (seedOrderCheck n)

theorem ordersFromLastTraceTable_singleton_append (n : Nat) (left right : List (List Bool))
    (stem : List Nat) : ordersFromLastTraceTable n (left ++ right) [stem] =
      ordersFromLastTraceTable n left [stem] ++ ordersFromLastTraceTable n right [stem] := by
  simp [ordersFromLastTraceTable, List.filter_append, List.map_append]

/-- Extend seeds using the first `n-1` generators to full unsigned orders. -/
def ordersFromReflectedLastSeeds (n : Nat) (p : List Nat) (seeds : List (List Nat)) : List (List Nat) :=
  ordersFromLastTraceTable n (lastProjectionTraces n p) seeds

theorem ordersFromReflectedLastSeeds_append (n : Nat) (p : List Nat) (left right : List (List Nat)) :
    ordersFromReflectedLastSeeds n p (left ++ right) =
      ordersFromReflectedLastSeeds n p left ++ ordersFromReflectedLastSeeds n p right := by
  simp only [ordersFromReflectedLastSeeds, ordersFromLastTraceTable, List.flatMap_append, List.filter_append]

private theorem fittedLastTrace (n : Nat) (width : 3 ≤ n) (p : List Nat) (stem : List Nat)
    (seed : stem ∈ profileSeeds p (n-1)) (trace : List Bool) (listed : trace ∈ profileTraces p (n-1))
    (passes : seedOrderCheck n (extendTrace (n-2) stem trace) = true) :
    reflectedRunsFit (unsignedAdjacentTrace 1 stem) trace = true := by
  have counts := (assembly_counts_and_traces (countAt p) (profileTraces p)
    (profileTraces_sizes p) (n-1) seed).1
  have within := assembleWords_bounded (countAt p) (profileTraces p) (n-1) seed
  have highest : n-2+1 = n-1 := by omega
  have top := adjacentTrace_extend_top (n-2) stem trace (by simpa only [highest] using within)
    (by
      rw [counts (n-2) (by omega), (profileTraces_sizes p (n-1) (by omega) trace listed).1]
      congr 1)
  rw [highest] at top
  have lower := adjacentTrace_extend_below (n-2) 1 (by omega) stem trace
  have extended : extendTrace (n-2) stem trace ∈
      extendSeeds (profileTraces p) (n-1) (profileSeeds p (n-1)) 1 := by
    simp only [extendSeeds, Nat.add_zero, show (n-1)-1 = n-2 by omega]
    exact List.mem_flatMap.mpr ⟨stem, seed, List.mem_map.mpr ⟨trace, listed, rfl⟩⟩
  have assembled : extendTrace (n-2) stem trace ∈ assembleWords (countAt p) (profileTraces p) n := by
    unfold profileSeeds at extended
    rw [extendSeeds_from_assembly _ _ _ _ (by omega), show n-1+1 = n by omega] at extended
    exact extended
  have bounded := assembleWords_bounded (countAt p) (profileTraces p) n assembled
  simp only [seedOrderCheck, Bool.and_eq_true] at passes
  have fit := reflectedRunsFit_of_symmetryMinimumAtWidth n (by omega) _ bounded
    ((symmetryMinimumByPrefix_eq n _ bounded).symm.trans passes.1.2)
  simpa only [lower,top] using fit

/-- The early boundary check preserves the full unsigned cover and its order. -/
theorem ordersFor_eq_reflectedLastSeeds (n : Nat) (width : 3 ≤ n) (p : List Nat) :
    ordersFor n p = ordersFromReflectedLastSeeds n p (maximalRunSeeds p (n-1)) := by
  rw [ordersFor_eq_maximalRunSeeds n (n-1) p (by omega) (by omega)]
  unfold ordersFromSeeds ordersFromReflectedLastSeeds ordersFromLastTraceTable lastProjectionTraces
  simp only [show n-(n-1) = 1 by omega, extendSeeds, Nat.add_zero,
    show (n-1)-1 = n-2 by omega]
  rw [List.filter_flatMap, List.filter_flatMap]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro stem listed
  simp only [List.filter_map, List.filter_filter, Function.comp_apply]
  apply congrArg (List.map (extendTrace (n-2) stem))
  apply List.filter_congr
  intro trace member
  have seed : stem ∈ profileSeeds p (n-1) := (List.mem_filter.mp listed).1
  cases passes : seedOrderCheck n (extendTrace (n-2) stem trace) with
  | false => simp [passes]
  | true =>
    have fit := fittedLastTrace n width p stem seed trace member passes
    simp [passes,fit]

private theorem extendSeeds_filter_maximalRun (p : List Nat) (start : Nat) (width : 2 ≤ start)
    (seeds : List (List Nat)) (steps : Nat) :
    extendSeeds (profileTraces p) start (seeds.filter hasMaximalFirstRun) steps =
      (extendSeeds (profileTraces p) start seeds steps).filter hasMaximalFirstRun := by
  have empty : extendSeeds (profileTraces p) start [] steps = [] := by
    induction steps with
    | zero => rfl
    | succ steps ih => simp only [extendSeeds, ih, List.flatMap_nil]
  induction seeds with
  | nil => simp [empty]
  | cons seed rest ih =>
    rw [show seed :: rest = [seed] ++ rest from rfl, List.filter_append,
      extendSeeds_append, extendSeeds_append, List.filter_append, ih]
    congr 1
    have same (w : List Nat) (member : w ∈ extendSeeds (profileTraces p) start [seed] steps) :
        hasMaximalFirstRun w = hasMaximalFirstRun seed := by
      unfold hasMaximalFirstRun
      rw [firstTrace_of_extendedSingleton (profileTraces p) start width seed steps member]
    by_cases fit : hasMaximalFirstRun seed = true
    · rw [List.filter_cons, List.filter_nil, fit, ite_eq_left rfl]
      exact (List.filter_eq_self.mpr (fun w h => (same w h).trans fit)).symm
    · have rejected := Bool.eq_false_iff.mpr fit
      rw [List.filter_cons, List.filter_nil, rejected, ite_eq_right (by decide), empty]
      exact (List.filter_eq_nil_iff.mpr (fun w h => Bool.eq_false_iff.mp ((same w h).trans rejected))).symm

/-- Filter the first projection before extending it with the other generators. -/
def maximalRunSeedsFromTwo (p : List Nat) (start : Nat) : List (List Nat) :=
  if 2 ≤ start then extendSeeds (profileTraces p) 2 (maximalRunSeeds p 2) (start-2)
  else maximalRunSeeds p start

/-- Extend an initial two-generator stem by one generator. -/
def threeStemExtensions (p : List Nat) (seed : List Nat) : List (List Nat) :=
  extendSeeds (profileTraces p) 2 [seed] 1

theorem maximalRunSeedsFromTwo_three (p : List Nat) :
    maximalRunSeedsFromTwo p 3 = (maximalRunSeeds p 2).flatMap (threeStemExtensions p) := by
  change extendSeeds (profileTraces p) 2 (maximalRunSeeds p 2) 1 = _
  generalize maximalRunSeeds p 2 = seeds
  induction seeds with
  | nil => rfl
  | cons seed rest ih =>
    rw [show seed :: rest = [seed] ++ rest from rfl, extendSeeds_append, List.flatMap_append, ih]
    simp [threeStemExtensions]

theorem maximalRunSeedsFromTwo_eq (p : List Nat) (start : Nat) :
    maximalRunSeedsFromTwo p start = maximalRunSeeds p start := by
  by_cases wide : 2 ≤ start
  · rw [maximalRunSeedsFromTwo,ite_eq_left wide,maximalRunSeeds,
      extendSeeds_filter_maximalRun p 2 (by decide)]
    unfold profileSeeds
    rw [extendSeeds_from_assembly _ _ _ _ (by decide),Nat.add_sub_of_le wide]
    rfl
  · simp [maximalRunSeedsFromTwo,wide]

/-- Assemble a batch from a lower starting width and apply the early reflection
check before inserting its last generator. -/
def ordersFromReflectedSeeds (n start : Nat) (p : List Nat) (seeds : List (List Nat)) :
    List (List Nat) :=
  ordersFromReflectedLastSeeds n p (extendSeeds (profileTraces p) start seeds (n-1-start))

/-- Extend a batch of profile seeds by one generator. -/
def extendProfileSeeds (p : List Nat) (start : Nat) (seeds : List (List Nat)) : List (List Nat) :=
  extendSeeds (profileTraces p) start seeds 1

private theorem extendSeeds_from_next (allowed : Nat → List (List Bool))
    (start : Nat) (seeds : List (List Nat)) (steps : Nat) :
    extendSeeds allowed start seeds (steps+1) =
      extendSeeds allowed (start+1) (extendSeeds allowed start seeds 1) steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    change (extendSeeds allowed start seeds (steps+1)).flatMap (fun w =>
        (allowed (start+(steps+1))).map (extendTrace (start+(steps+1)-1) w)) =
      (extendSeeds allowed (start+1) (extendSeeds allowed start seeds 1) steps).flatMap (fun w =>
        (allowed (start+1+steps)).map (extendTrace (start+1+steps-1) w))
    rw [ih, show start + (steps+1) = start+1+steps by omega]

theorem ordersFromReflectedSeeds_from_next (n start : Nat) (p : List Nat)
    (seeds : List (List Nat)) (within : start+1 < n) :
    ordersFromReflectedSeeds n start p seeds =
      ordersFromReflectedSeeds n (start+1) p (extendProfileSeeds p start seeds) := by
  unfold ordersFromReflectedSeeds extendProfileSeeds
  rw [show n-1-start = (n-1-(start+1))+1 by omega, extendSeeds_from_next]

theorem ordersFromReflectedSeeds_append (n start : Nat) (p : List Nat) (left right : List (List Nat)) :
    ordersFromReflectedSeeds n start p (left ++ right) =
      ordersFromReflectedSeeds n start p left ++ ordersFromReflectedSeeds n start p right := by
  simp only [ordersFromReflectedSeeds, extendSeeds_append, ordersFromReflectedLastSeeds_append]

theorem ordersFor_eq_reflectedSeeds (n start : Nat) (p : List Nat) (width : 2 ≤ start)
    (within : start < n) :
    ordersFor n p = ordersFromReflectedSeeds n start p (maximalRunSeeds p start) := by
  rw [ordersFor_eq_reflectedLastSeeds n (by omega) p]
  unfold ordersFromReflectedSeeds maximalRunSeeds profileSeeds
  rw [extendSeeds_filter_maximalRun p start width,
    extendSeeds_from_assembly _ _ _ _ (by omega), Nat.add_sub_of_le (by omega : start ≤ n-1)]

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
    obtain ⟨counts,traces⟩ := assembly_counts_and_traces (countAt p) (profileTraces p)
      (profileTraces_sizes p) n assembled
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
