import Proofs.TwelveCrossingReduction
import Proofs.ClosureOrbitTest
import Proofs.FiveStrandProjectionSymmetry

/-! Unsigned orders for the unseparated five-strand core at twelve crossings. -/

namespace Jones.TwelveCrossing

open OverlapPartition AdjacentProjection

private def wordsOn (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => (wordsOn alphabet k).flatMap fun w => alphabet.map (· :: w)

private theorem mem_wordsOn (alphabet : List α) (w : List α) (within : ∀ a ∈ w, a ∈ alphabet) :
    w ∈ wordsOn alphabet w.length := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons a w ih =>
    exact List.mem_flatMap.mpr ⟨w,ih (fun b mem => within b (List.mem_cons_of_mem _ mem)),
      List.mem_map.mpr ⟨a,within a List.mem_cons_self,rfl⟩⟩

/-- Give each generator two occurrences and add the supplied extra crossings. -/
def profileFor (extra : List (Fin n)) : List Nat :=
  (List.finRange n).map fun i => 2 + extra.count i

/-- Candidate multiplicity profiles with a fixed number of extra crossings. -/
def multiplicityProfiles (n excess : Nat) : List (List Nat) :=
  ((wordsOn (List.finRange n) excess).map profileFor).eraseDups

theorem mem_multiplicityProfiles (extra : List (Fin n)) (size : extra.length = excess) :
    profileFor extra ∈ multiplicityProfiles n excess := by
  apply List.mem_eraseDups.mpr
  exact List.mem_map_of_mem (by
    simpa only [size] using mem_wordsOn (List.finRange n) extra (fun x _ => List.mem_finRange x))

private theorem length_of_mem_wordsOn {alphabet : List α} {k : Nat} {w : List α}
    (listed : w ∈ wordsOn alphabet k) : w.length = k := by
  induction k generalizing w with
  | zero =>
    simp [wordsOn] at listed
    simp [listed]
  | succ k ih =>
    obtain ⟨tail, tailListed, consListed⟩ := List.mem_flatMap.mp listed
    obtain ⟨letter, _, rfl⟩ := List.mem_map.mp consListed
    simp [ih tailListed]

theorem exists_extra_of_mem_multiplicityProfiles {n excess : Nat} {p : List Nat}
    (listed : p ∈ multiplicityProfiles n excess) :
    ∃ extra : List (Fin n), extra.length = excess ∧ profileFor extra = p := by
  obtain ⟨extra, member, eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp listed)
  exact ⟨extra, length_of_mem_wordsOn member, eq⟩

theorem profileFor_get (extra : List (Fin n)) (i : Fin n) :
    (profileFor extra)[i.val]?.getD 0 = 2 + extra.count i := by
  simp [profileFor]

private def profile (extra : List (Fin 4)) : List Nat :=
  (List.finRange 4).map fun i => 2 + extra.count i

/-- All profiles with two occurrences per gap and four extra crossings. -/
def profiles : List (List Nat) :=
  ((wordsOn (List.finRange 4) 4).map profile).eraseDups

private def multiplicity (p : List Nat) (i : Nat) : Nat := p[i]?.getD 0

private theorem multiplicity_profile (extra : List (Fin 4)) (i : Fin 4) :
    multiplicity (profile extra) i.val = 2 + extra.count i := by
  simp [multiplicity,profile]

private def traceOrders (lo hi : Nat) : List (List Bool) :=
  (wordsOn [false,true] (lo+hi)).filter fun w =>
    w.count false == lo && w.count true == hi &&
    (List.range w.length).all (fun k =>
      !decide ((w.drop k ++ w.take k).Pairwise fun a b => a = false ∨ b = true))

private theorem trace_length (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

/-- Adjacent projections that remain after the cyclic separation test. -/
abbrev unseparatedTraceOrders (lo hi : Nat) : List (List Bool) := traceOrders lo hi

theorem unseparatedTraceOrders_member (w : BraidWord n) (split : Nat) (inside : 0 < split ∧ split < n)
    (lo hi : Nat) (low : (w.map Crossing.index).count ⟨split-1,by omega⟩ = lo)
    (high : (w.map Crossing.index).count ⟨split,inside.2⟩ = hi)
    (unseparated : ¬ SeparatedAt split w) :
    unsignedAdjacentTrace split (unsigned w) ∈ unseparatedTraceOrders lo hi := by
  let trace := adjacentTrace split w
  rw [unsigned,← adjacentTrace_eq_unsigned]
  have lowCount : trace.count false = lo :=
    (adjacentTrace_count _ _ ⟨split-1,by omega⟩ false (by change split-1+1 = split; omega)).trans low
  have highCount : trace.count true = hi :=
    (adjacentTrace_count _ _ ⟨split,inside.2⟩ true rfl).trans high
  have size := trace_length trace
  have exactLength : trace.length = lo+hi := by omega
  have listed := mem_wordsOn [false,true] trace (by intro a _; cases a <;> simp)
  rw [exactLength] at listed
  refine List.mem_filter.mpr ⟨listed,?_⟩
  change (trace.count false == lo && trace.count true == hi &&
    (List.range trace.length).all (fun k =>
      !decide ((trace.drop k ++ trace.take k).Pairwise fun a b => a = false ∨ b = true))) = true
  simp only [lowCount,highCount,beq_self_eq_true,Bool.true_and]
  apply List.all_eq_true.mpr
  intro cut _
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  intro sorted
  exact unseparated ((separated_iff_trace_order split w).mpr ⟨cut,sorted⟩)

private def selectedOrder (w : List Nat) : Bool :=
  ClosurePermutation.fiveCycleTest (decodeIndices 4 w) && symmetryMinimumFour w

/-- The possible projections onto the first two generators of a profile. -/
def firstTraces (p : List Nat) : List (List Bool) :=
  traceOrders (multiplicity p 0) (multiplicity p 1)

/-- The possible projections onto the second and third generators. -/
def secondTraces (p : List Nat) : List (List Bool) :=
  traceOrders (multiplicity p 1) (multiplicity p 2)

/-- Possible projections onto the last two generators. -/
def thirdTraces (p : List Nat) : List (List Bool) :=
  traceOrders (multiplicity p 2) (multiplicity p 3)

private def ordersForExtensions (seed : List Nat) (second : List Bool)
    (lastTraces : List (List Bool)) : List (List Nat) :=
  let withThird := extendTrace 1 seed second
  (lastTraces.map (extendTrace 2 withThird)).filter selectedOrder

/-- Enumerate one batch after prescribing the first two adjacent projections. -/
def ordersForFirstTwoTraces (p : List Nat) (first second : List Bool) : List (List Nat) :=
  let seed := extendTrace 0 (List.replicate (multiplicity p 0) 0) first
  ordersForExtensions seed second ((thirdTraces p).filter (reflectedRunsFit first))

/-- Enumerate one batch of the profile with its first projection prescribed. -/
def ordersForFirstTrace (p : List Nat) (first : List Bool) : List (List Nat) :=
  (secondTraces p).flatMap (ordersForFirstTwoTraces p first)

/-- The assembled orders for one profile, restricted by the closure and symmetry tests. -/
def ordersFor (p : List Nat) : List (List Nat) :=
  (firstTraces p).flatMap (ordersForFirstTrace p)

/-- The orders of one profile after imposing the reversal test. -/
def reversalOrdersFor (p : List Nat) : List (List Nat) :=
  (ordersFor p).filter (reversalMinimum 4)

theorem ordersFor_eq_flatMap_firstTraces (p : List Nat) :
    ordersFor p = (firstTraces p).flatMap (ordersForFirstTrace p) := rfl

private theorem mem_extendTrace (k i : Nat) (w : List Nat) (trace : List Bool)
    (member : i ∈ w) : i ∈ extendTrace k w trace := by
  induction w generalizing trace with
  | nil => simp at member
  | cons a w ih =>
    have retained (rest : List Bool) : i ∈ a :: extendTrace k w rest := by
      rcases List.mem_cons.mp member with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ tail)
    unfold extendTrace
    split
    · exact List.mem_append_right _ (retained _)
    · exact retained _

private theorem head_extendTrace_ne_zero (k : Nat) (w : List Nat) (trace : List Bool)
    (head : w.head? ≠ some 0) : (extendTrace k w trace).head? ≠ some 0 := by
  cases w with
  | nil =>
    unfold extendTrace
    cases trace.count true <;> simp [List.replicate_succ]
  | cons i w =>
    have nonzero : i ≠ 0 := by simpa using head
    unfold extendTrace
    split
    · cases (trace.takeWhile id).length <;> simp [List.replicate_succ, nonzero]
    · simp [nonzero]

/-- When generator zero is present, a first projection starting with
generator one cannot give a symmetry-minimal order. -/
theorem ordersForFirstTrace_true_eq_empty (p : List Nat) (tail : List Bool)
    (positive : 0 < p[0]?.getD 0) : ordersForFirstTrace p (true :: tail) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro second _
  unfold ordersForFirstTwoTraces ordersForExtensions
  apply List.filter_eq_nil_iff.mpr
  intro w member
  obtain ⟨third, _, rfl⟩ := List.mem_map.mp member
  let base : List Nat := List.replicate (multiplicity p 0) 0
  let seed := extendTrace 0 base (true :: tail)
  let withThird := extendTrace 1 seed second
  have zero : 0 ∈ base := by simp [base, multiplicity, List.mem_replicate, Nat.ne_of_gt positive]
  have seedHead : seed.head? ≠ some 0 := by
    have count : 0 < multiplicity p 0 := positive
    obtain ⟨n, digits⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt count)
    simp [seed, base, digits, List.replicate_succ, extendTrace]
  have head := head_extendTrace_ne_zero 2 withThird third
    (head_extendTrace_ne_zero 1 seed second seedHead)
  have present := mem_extendTrace 2 0 withThird third
    (mem_extendTrace 1 0 seed second (mem_extendTrace 0 0 base _ zero))
  change ¬ selectedOrder (extendTrace 2 withThird third) = true
  simp [selectedOrder, symmetryMinimumFour_false_of_head_ne_zero _ head present]

/-- First projections that can start a symmetry-minimal order. -/
def initialTraces (p : List Nat) : List (List Bool) :=
  (firstTraces p).filter fun trace => trace.head? != some true

/-- Enumerate orders with explicitly supplied lists of adjacent projections. -/
def ordersForTraceBlock (p : List Nat) (firsts seconds thirds : List (List Bool)) : List (List Nat) :=
  firsts.flatMap fun first =>
    let seed := extendTrace 0 (List.replicate (multiplicity p 0) 0) first
    let lastTraces := thirds.filter (reflectedRunsFit first)
    seconds.flatMap fun second => ordersForExtensions seed second lastTraces

theorem ordersFor_eq_traceBlock (p : List Nat) (positive : 0 < p[0]?.getD 0) :
    ordersFor p = ordersForTraceBlock p (initialTraces p) (secondTraces p) (thirdTraces p) := by
  have removeTrue (traces : List (List Bool)) :
      traces.flatMap (ordersForFirstTrace p) =
        (traces.filter fun trace => trace.head? != some true).flatMap (ordersForFirstTrace p) := by
    induction traces with
    | nil => rfl
    | cons trace more ih =>
      cases trace with
      | nil => simp [List.filter_cons, ih]
      | cons head tail =>
        cases head with
        | false => simp [List.filter_cons, ih]
        | true => simp [ordersForFirstTrace_true_eq_empty p tail positive, ih]
  rw [ordersFor_eq_flatMap_firstTraces, removeTrue]
  rfl

theorem ordersForTraceBlock_append_first (p : List Nat) (first more seconds thirds : List (List Bool)) :
    ordersForTraceBlock p (first ++ more) seconds thirds =
      ordersForTraceBlock p first seconds thirds ++ ordersForTraceBlock p more seconds thirds := by
  simp [ordersForTraceBlock, List.flatMap_append]

theorem ordersForTraceBlock_append_second (p : List Nat) (first : List Bool)
    (seconds more thirds : List (List Bool)) :
    ordersForTraceBlock p [first] (seconds ++ more) thirds =
      ordersForTraceBlock p [first] seconds thirds ++ ordersForTraceBlock p [first] more thirds := by
  simp [ordersForTraceBlock, List.flatMap_append]

private theorem extendTrace_bounded {width k : Nat} (high : k+1 < width)
    {w : List Nat} (bounded : ∀ i ∈ w, i < width) (trace : List Bool) :
    ∀ i ∈ extendTrace k w trace, i < width := by
  induction w generalizing trace with
  | nil =>
    intro i member
    change i ∈ List.replicate (trace.count true) (k+1) at member
    exact (List.eq_of_mem_replicate member) ▸ high
  | cons a w ih =>
    have tail (rest : List Bool) : ∀ i ∈ a :: extendTrace k w rest, i < width := by
      intro i member
      rcases List.mem_cons.mp member with rfl | retained
      · exact bounded _ List.mem_cons_self
      · exact ih (fun j hm => bounded j (List.mem_cons_of_mem _ hm)) rest i retained
    intro i member
    unfold extendTrace at member
    split at member
    · rcases List.mem_append.mp member with new | old
      · exact (List.eq_of_mem_replicate new) ▸ high
      · exact tail _ i old
    · exact tail _ i member

theorem ordersForTraceBlock_filter_reversalFour (p : List Nat)
    (firsts seconds thirds : List (List Bool)) :
    (ordersForTraceBlock p firsts seconds thirds).filter (reversalMinimum 4) =
      (ordersForTraceBlock p firsts seconds thirds).filter reversalMinimumFour := by
  apply List.filter_congr
  intro w member
  apply (reversalMinimumFour_eq w ?_).symm
  unfold ordersForTraceBlock at member
  obtain ⟨first,_,firstBatch⟩ := List.mem_flatMap.mp member
  obtain ⟨second,_,secondBatch⟩ := List.mem_flatMap.mp firstBatch
  unfold ordersForExtensions at secondBatch
  obtain ⟨third,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp secondBatch).1
  refine extendTrace_bounded (k := 2) (by decide)
    (extendTrace_bounded (k := 1) (by decide) (extendTrace_bounded (k := 0) (by decide) ?_ first) second) third
  intro i listed
  exact (List.eq_of_mem_replicate listed) ▸ (by decide : 0 < 4)

private theorem ordersForTraceBlock_eq_nil_of_short_first (p : List Nat) (first : List Bool)
    (seconds thirds : List (List Bool)) (countEq : first.count false = multiplicity p 0)
    (short : initialZeroRunIsMaximal first = false) : ordersForTraceBlock p [first] seconds thirds = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w member
  simp only [ordersForTraceBlock, List.flatMap_cons, List.flatMap_nil, List.append_nil] at member
  obtain ⟨second, _, row⟩ := List.mem_flatMap.mp member
  unfold ordersForExtensions at row
  obtain ⟨listed, passes⟩ := List.mem_filter.mp row
  obtain ⟨third, _, rfl⟩ := List.mem_map.mp listed
  simp only [selectedOrder, Bool.and_eq_true] at passes
  have maximal := initialZeroRunIsMaximal_of_symmetryMinimumFour _ passes.2
  rw [firstTrace_of_extensions (multiplicity p 0) first second third countEq, short] at maximal
  contradiction

/-- First projections whose leading zero run is maximal under rotation. -/
def initialTracesWithMaximalRun (p : List Nat) : List (List Bool) :=
  (initialTraces p).filter initialZeroRunIsMaximal

private theorem initialTrace_count_false {p : List Nat} {first : List Bool}
    (member : first ∈ initialTraces p) : first.count false = multiplicity p 0 := by
  have listed := (List.mem_filter.mp member).1
  unfold firstTraces traceOrders at listed
  have tested := (List.mem_filter.mp listed).2
  simp only [Bool.and_eq_true, beq_iff_eq] at tested
  exact tested.1.1

private theorem ordersForTraceBlock_remove_short_first (p : List Nat)
    (firsts seconds thirds : List (List Bool))
    (counts : ∀ first ∈ firsts, first.count false = multiplicity p 0) :
    ordersForTraceBlock p firsts seconds thirds =
      ordersForTraceBlock p (firsts.filter initialZeroRunIsMaximal) seconds thirds := by
  induction firsts with
  | nil => rfl
  | cons first rest ih =>
    have countFirst := counts first List.mem_cons_self
    have countRest : ∀ a ∈ rest, a.count false = multiplicity p 0 :=
      fun a member => counts a (List.mem_cons_of_mem _ member)
    rw [show first :: rest = [first] ++ rest from rfl, ordersForTraceBlock_append_first, ih countRest]
    cases maximal : initialZeroRunIsMaximal first
    · rw [ordersForTraceBlock_eq_nil_of_short_first p first seconds thirds countFirst maximal]
      simp [maximal]
    · simp only [List.singleton_append, List.filter_cons, maximal, ite_true]
      exact (ordersForTraceBlock_append_first p [first] _ seconds thirds).symm

theorem ordersFor_eq_traceBlock_maximalRun (p : List Nat) (positive : 0 < p[0]?.getD 0) :
    ordersFor p = ordersForTraceBlock p (initialTracesWithMaximalRun p) (secondTraces p) (thirdTraces p) := by
  rw [ordersFor_eq_traceBlock p positive, initialTracesWithMaximalRun]
  exact ordersForTraceBlock_remove_short_first p _ _ _
    (fun _ member => initialTrace_count_false member)

def unsignedOrders : List (List Nat) := profiles.flatMap ordersFor

theorem decode_unsigned (w : BraidWord n) :
    decodeIndices n (unsigned w) = w.map Crossing.index := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have step : decodeIndices n (unsigned (c :: w)) = c.index :: decodeIndices n (unsigned w) := by
      simp [decodeIndices,unsigned,c.index.isLt]
    rw [step,List.map_cons,ih]

theorem member_unsignedOrders (w : BraidWord 4) (extra : List (Fin 4)) (extraSize : extra.length = 4)
    (counts : ∀ i, (w.map Crossing.index).count i = 2 + extra.count i)
    (normal : IsNormal w) (minimum : symmetryMinimum 4 (unsigned w) = true)
    (knot : IsKnot ⟨4,w⟩)
    (unseparated : ∀ cut, 0 < cut → cut < 4 → ¬ SeparatedAt cut w) :
    unsigned w ∈ unsignedOrders := by
  have prof : profile extra ∈ profiles := by
    apply List.mem_eraseDups.mpr
    apply List.mem_map_of_mem
    simpa only [extraSize] using mem_wordsOn (List.finRange 4) extra (fun x _ => List.mem_finRange x)
  have count (i : Nat) (hi : i < 4) :
      (unsigned w).count i = multiplicity (profile extra) i :=
    (count_unsigned w ⟨i,hi⟩).trans ((counts ⟨i,hi⟩).trans (multiplicity_profile extra ⟨i,hi⟩).symm)
  have traces (k : Nat) (positive : 0 < k) (inside : k < 4) :
      unsignedAdjacentTrace k (unsigned w) ∈
        traceOrders (multiplicity (profile extra) (k-1)) (multiplicity (profile extra) k) :=
    unseparatedTraceOrders_member _ _ ⟨positive,inside⟩ _ _
      ((count_unsigned w ⟨k-1,by omega⟩).symm.trans (count _ (by omega)))
      ((count_unsigned w ⟨k,inside⟩).symm.trans (count _ inside)) (unseparated _ positive inside)
  have connected : ClosurePermutation.cycleCount (decodeIndices 4 (unsigned w)) = 1 := by
    rw [decode_unsigned,← ClosurePermutation.componentCount_eq_cycleCount]
    exact knot
  have bounded : ∀ i ∈ unsigned w, i < 4 := by
    intro i member
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp member
    exact c.index.isLt
  have minimumFour := (symmetryMinimumFour_eq (unsigned w) bounded).trans minimum
  have reflected := reflectedRunsFit_of_symmetryMinimumFour (unsigned w) bounded normal minimumFour
  have shape := normalOrderFour_eq_extendTrace (unsigned w)
  rw [show normalOrder 4 (unsigned w) = unsigned w from normal, count 0 (by decide)] at shape
  refine List.mem_flatMap.mpr ⟨_, prof, List.mem_flatMap.mpr ⟨_, traces 1 (by decide) (by decide),
    List.mem_flatMap.mpr ⟨_, traces 2 (by decide) (by decide), List.mem_filter.mpr ⟨?_, ?_⟩⟩⟩⟩
  · exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨traces 3 (by decide) (by decide), reflected⟩,
      shape.symm⟩
  · exact Bool.and_eq_true_iff.mpr
      ⟨ClosurePermutation.fiveCycleTest_of_cycleCount_one _ connected, minimumFour⟩

/-- Detection through twelve crossings reduces to the listed unsigned orders
that are also minimal under reversal. -/
theorem reduce_twelve_to_reversal_orders
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨
      ∃ w : BraidWord 4, w.length = 12 ∧ unsigned w ∈ unsignedOrders ∧
        reversalMinimum 4 (unsigned w) = true ∧ IsLeastNormal w ∧
        IsKnot ⟨4,w⟩ ∧ ShortBoundarySigns ⟨4,w⟩ ∧ jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧
        (IsUnknot b ↔ IsUnknot ⟨4,w⟩) := by
  rcases reduce_twelve_to_five_strand_core detectEleven b length knot unit with done | ⟨width,_,_⟩
  · exact .inl done
  obtain ⟨n,w⟩ := b
  change n = 4 at width
  subst n
  obtain ⟨v,size,normal,minimal,least,reversal,vKnot,vUnit,equiv⟩ := leastNormalReversalReflection w knot
  have vUnit := vUnit.trans unit
  rcases reduce_twelve_to_nonseparated_core detectEleven ⟨4,v⟩ (size ▸ length) vKnot vUnit with
    done | ⟨_,vSize,ends,joined,extra,extraSize,counts⟩
  · exact .inl (equiv.mpr done)
  · have member := member_unsignedOrders v extra extraSize counts normal least vKnot
      (fun cut pos inside => joined cut ⟨pos,inside⟩)
    exact .inr ⟨v,vSize,member,reversal,minimal,vKnot,ends,vUnit,equiv⟩

/-- After the eleven-crossing bound, detection through twelve crossings reduces
to the listed unsigned five-strand orders. -/
theorem reduce_twelve_to_orders
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨
      ∃ w : BraidWord 4, w.length = 12 ∧ unsigned w ∈ unsignedOrders ∧ IsLeastNormal w ∧
        IsKnot ⟨4,w⟩ ∧ ShortBoundarySigns ⟨4,w⟩ ∧ jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧
        (IsUnknot b ↔ IsUnknot ⟨4,w⟩) := by
  rcases reduce_twelve_to_reversal_orders detectEleven b length knot unit with done |
    ⟨w,size,order,_,rest⟩
  · exact .inl done
  · exact .inr ⟨w,size,order,rest⟩

theorem unseparatedTraceOrders_counts {lo hi : Nat} {trace : List Bool}
    (listed : trace ∈ unseparatedTraceOrders lo hi) : trace.count false = lo ∧ trace.count true = hi := by
  unfold unseparatedTraceOrders traceOrders at listed
  have tested := (List.mem_filter.mp listed).2
  simp only [Bool.and_eq_true,beq_iff_eq] at tested
  exact tested.1

theorem unseparatedTraceOrders_not_sorted {lo hi : Nat} {trace : List Bool}
    (listed : trace ∈ unseparatedTraceOrders lo hi) (positive : 0 < trace.length) :
    ¬ trace.Pairwise (fun a b => a = false ∨ b = true) := by
  unfold unseparatedTraceOrders traceOrders at listed
  have tested := (List.mem_filter.mp listed).2
  simp only [Bool.and_eq_true] at tested
  have atZero := List.all_eq_true.mp tested.2 0 (List.mem_range.mpr positive)
  simpa only [List.drop_zero,List.take_zero,List.append_nil,Bool.not_eq_true',decide_eq_false_iff_not] using atZero

end Jones.TwelveCrossing
