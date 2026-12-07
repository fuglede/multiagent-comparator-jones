import Proofs.ThirteenCrossingOrderCover
import Proofs.BoundarySingletonArcFilter
import Proofs.MatchingTable4
import Proofs.MatchingTable6

/-! Signed candidates for the four- and six-strand thirteen-crossing cores. -/

namespace Jones.ThirteenCrossing

open AdjacentProjection OverlapPartition BraidRunSigns BoundaryMatchingTransfer

private def matchingTest (a : Braid) : Bool :=
  match a with
  | ⟨3,w⟩ => unitAtTwo Strands4.model w
  | ⟨5,w⟩ => unitAtTwo Strands6.model w
  | _ => true

private theorem matchingTest_of_unit (w : BraidWord n)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : matchingTest ⟨n,w⟩ = true := by
  by_cases three : n = 3
  · subst n
    exact unitAtTwo_of_unit Strands4.model Strands4.vertical Strands4.closes_le Strands4.loops_le_one w unit
  by_cases five : n = 5
  · subst n
    exact unitAtTwo_of_unit Strands6.model Strands6.vertical Strands6.closes_le Strands6.loops_le_one w unit
  unfold matchingTest
  split
  · rename_i _ same
    exact (three (congrArg Braid.gaps same)).elim
  · rename_i _ same
    exact (five (congrArg Braid.gaps same)).elim
  · rfl

private def signingChecks (w : BraidWord n) (hints : List LoweringHint) : Bool :=
  firstPositive w && seamSigns w && checkEnds w && BoundaryDouble.singletonBoundaryArcsPass w &&
    noApplicableHints w hints

/-- Signings of a listed order that survive short cancellations, boundary
conditions, checked lowering moves, and the width-appropriate matching test. -/
def signedCandidates (n : Nat) (r : List Nat) (hints : List LoweringHint) : List (BraidWord n) :=
  (signings (decodeIndices n r)).filter fun w => signingChecks w hints && matchingTest ⟨n,w⟩

/-- The six-strand superset computed by a packed residue check. -/
def signedPackedCandidates6 (r : List Nat) (hints : List LoweringHint) : List (BraidWord 5) :=
  let order := decodeIndices 5 r
  packedUnitAtTwoForModelSparse Strands6.model order
    ((signings order).filter fun w => signingChecks w hints)

theorem mem_signedPackedCandidates6_of_mem {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord 5} (member : w ∈ signedCandidates 5 r hints) : w ∈ signedPackedCandidates6 r hints := by
  obtain ⟨listed,checks⟩ := List.mem_filter.mp member
  simp only [Bool.and_eq_true] at checks
  unfold signedPackedCandidates6
  rw [packedUnitAtTwoForModelSparse_eq]
  refine mem_packedUnitAtTwoForModel_of_unitAtTwo Strands6.model Strands6.loops_le_one Strands6.capLoop_fixed
    ?_ (List.mem_filter.mpr ⟨listed,checks.1⟩) checks.2
  intro v eligible
  exact signings_indices_at_width (List.mem_filter.mp eligible).1

theorem mem_signedCandidates_withoutHints {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord n} (member : w ∈ signedCandidates n r hints) :
    w ∈ signedCandidates n r [] := by
  obtain ⟨listed,checks⟩ := List.mem_filter.mp member
  simp only [signingChecks, Bool.and_eq_true] at checks
  exact List.mem_filter.mpr ⟨listed, by
    simpa only [signingChecks, noApplicableHints, List.all_nil, Bool.and_true, Bool.and_eq_true]
      using And.intro checks.1.1 checks.2⟩

private def hintSlots (length : Nat) (hints : List LoweringHint) : List (Nat × Nat × Nat) :=
  hints.filterMap fun h => BraidReduction.braidSlots length h.cut h.first h.second h.third

private theorem hintSlots_pass {w : BraidWord n} {hints : List LoweringHint}
    (pass : noApplicableHints w hints = true) :
    (hintSlots w.length hints).all (fun ps => !(BraidReduction.signsAtSlots w ps)) = true := by
  apply List.all_eq_true.mpr
  intro ps member
  obtain ⟨h,listed,computed⟩ := List.mem_filterMap.mp member
  rw [BraidReduction.signsAtSlots_correct _ _ _ _ _ _ computed]
  exact List.all_eq_true.mp pass h listed

/-- Generate the signings after applying the slot constraints, before the remaining checks. -/
def signingsWithSlots (n : Nat) (r : List Nat) (hints : List LoweringHint) : List (BraidWord n) :=
  let order := decodeIndices n r
  signingsAvoidingSlots order (hintSlots order.length hints)

private def signingInputsWithSlots (n : Nat) (r : List Nat) (hints : List LoweringHint) :
    List (BraidWord n) :=
  (signingsWithSlots n r hints).filter fun w => signingChecks w hints

private theorem mem_signingInputsWithSlots {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord n} (member : w ∈ signedCandidates n r hints) :
    w ∈ signingInputsWithSlots n r hints ∧ matchingTest ⟨n,w⟩ = true := by
  obtain ⟨listed,checks⟩ := List.mem_filter.mp member
  obtain ⟨signCheck, unit⟩ := Bool.and_eq_true_iff.mp checks
  have hintPass : noApplicableHints w hints = true := (Bool.and_eq_true_iff.mp signCheck).2
  have length : w.length = (decodeIndices n r).length := by
    simpa only [List.length_map] using congrArg List.length (signings_indices_at_width listed)
  have pruned := mem_signingsAvoidingSlots listed (length ▸ hintSlots_pass hintPass)
  exact ⟨List.mem_filter.mpr ⟨pruned,signCheck⟩,unit⟩

/-- Apply the sign constraints of the hints while generating the signings. -/
def signedCandidatesWithSlots (n : Nat) (r : List Nat) (hints : List LoweringHint) : List (BraidWord n) :=
  (signingInputsWithSlots n r hints).filter fun w => matchingTest ⟨n,w⟩

/-- The sign checks applied after slot pruning for five-strand words. -/
def fiveSigningChecks (hints : List LoweringHint) (w : BraidWord 4) : Bool := signingChecks w hints

theorem signedCandidatesWithSlots_five_eq (r : List Nat) (hints : List LoweringHint) :
    signedCandidatesWithSlots 4 r hints = (signingsWithSlots 4 r hints).filter (fiveSigningChecks hints) := by
  simp [signedCandidatesWithSlots, signingInputsWithSlots, matchingTest] <;> rfl

theorem mem_signedCandidatesWithSlots_of_mem {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord n} (member : w ∈ signedCandidates n r hints) :
    w ∈ signedCandidatesWithSlots n r hints :=
  List.mem_filter.mpr (mem_signingInputsWithSlots member)

theorem signedCandidatesWithSlots_indices {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord n} (listed : w ∈ signedCandidatesWithSlots n r hints) :
    w.map Crossing.index = decodeIndices n r :=
  signingsAvoidingSlots_indices (List.mem_filter.mp (List.mem_filter.mp listed).1).1

theorem signedCandidatesWithSlots_runSigns {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord n} (listed : w ∈ signedCandidatesWithSlots n r hints) :
    w ∈ BraidRunSigns.signings (decodeIndices n r) :=
  signings_of_signingsAvoidingSlots (List.mem_filter.mp (List.mem_filter.mp listed).1).1

theorem signedCandidatesWithSlots_endChecks {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord n} (listed : w ∈ signedCandidatesWithSlots n r hints) :
    firstPositive w = true ∧ checkEnds w = true := by
  have checks := (List.mem_filter.mp (List.mem_filter.mp listed).1).2
  simp only [signingChecks,Bool.and_eq_true] at checks
  exact ⟨checks.1.1.1.1,checks.1.1.2⟩

theorem mem_signedCandidatesWithSlots_withoutHints {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord n} (member : w ∈ signedCandidatesWithSlots n r hints) :
    w ∈ signedCandidatesWithSlots n r [] := by
  obtain ⟨input, tested⟩ := List.mem_filter.mp member
  obtain ⟨signing, checks⟩ := List.mem_filter.mp input
  have listed : w ∈ signedCandidates n r hints :=
    List.mem_filter.mpr ⟨signings_of_signingsAvoidingSlots signing, Bool.and_eq_true_iff.mpr ⟨checks,tested⟩⟩
  exact mem_signedCandidatesWithSlots_of_mem (mem_signedCandidates_withoutHints listed)

private theorem mem_packedSigningInputsForModel (model : Model n (Fin size))
    (loopsBound : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (loopEndpoint : ∀ m i, (model.appendSmoothing m (i,true)).1 ≠ 0 →
      (model.appendSmoothing m (i,true)).2 = m)
    {r : List Nat} {hints : List LoweringHint} {w : BraidWord n}
    (eligible : w ∈ signingInputsWithSlots n r hints) (unit : unitAtTwo model w = true) :
    w ∈ packedUnitAtTwoForModelSparse model (decodeIndices n r) (signingInputsWithSlots n r hints) := by
  rw [packedUnitAtTwoForModelSparse_eq]
  refine mem_packedUnitAtTwoForModel_of_unitAtTwo model loopsBound loopEndpoint ?_ eligible unit
  intro v listed
  exact signingsAvoidingSlots_indices (List.mem_filter.mp listed).1

/-- Use the packed four-strand evaluator after pruning sign slots from the hints. -/
def signedPackedCandidates4WithSlots (r : List Nat) (hints : List LoweringHint) : List (BraidWord 3) :=
  packedUnitAtTwoForModelSparse Strands4.model (decodeIndices 3 r) (signingInputsWithSlots 3 r hints)

theorem mem_signedPackedCandidates4WithSlots_of_mem {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord 3} (member : w ∈ signedCandidates 3 r hints) :
    w ∈ signedPackedCandidates4WithSlots r hints := by
  obtain ⟨eligible,unit⟩ := mem_signingInputsWithSlots member
  exact mem_packedSigningInputsForModel Strands4.model Strands4.loops_le_one Strands4.capLoop_fixed
    eligible unit

/-- Use the same early sign constraints with the packed six-strand evaluator. -/
def signedPackedCandidates6WithSlots (r : List Nat) (hints : List LoweringHint) : List (BraidWord 5) :=
  packedUnitAtTwoForModelSparse Strands6.model (decodeIndices 5 r) (signingInputsWithSlots 5 r hints)

theorem mem_signedPackedCandidates6WithSlots_of_mem {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord 5} (member : w ∈ signedCandidates 5 r hints) :
    w ∈ signedPackedCandidates6WithSlots r hints := by
  obtain ⟨eligible,unit⟩ := mem_signingInputsWithSlots member
  exact mem_packedSigningInputsForModel Strands6.model Strands6.loops_le_one Strands6.capLoop_fixed
    eligible unit

/-- Compute the packed candidates before or after a split in one order's signings. -/
def signedPackedCandidates6WithSlotsPart (r : List Nat) (hints : List LoweringHint)
    (split : Nat) (after : Bool) : List (BraidWord 5) :=
  let words := signingInputsWithSlots 5 r hints
  packedUnitAtTwoForModelSparse Strands6.model (decodeIndices 5 r)
    (if after then words.drop split else words.take split)

theorem signedPackedCandidates6WithSlots_all_of_parts (r : List Nat) (hints : List LoweringHint)
    (split : Nat) (finish : BraidWord 5 → Bool)
    (first : (signedPackedCandidates6WithSlotsPart r hints split false).all finish = true)
    (last : (signedPackedCandidates6WithSlotsPart r hints split true).all finish = true) :
    (signedPackedCandidates6WithSlots r hints).all finish = true := by
  apply List.all_eq_true.mpr
  intro w member
  let words := signingInputsWithSlots 5 r hints
  have conforms : ∀ v ∈ words.take split ++ words.drop split,
      v.map Crossing.index = decodeIndices 5 r := by
    rw [List.take_append_drop]
    intro v listed
    exact signingsAvoidingSlots_indices (List.mem_filter.mp listed).1
  have combined : w ∈ packedUnitAtTwoForModelSparse Strands6.model (decodeIndices 5 r)
      (words.take split ++ words.drop split) := by
    simpa only [List.take_append_drop, signedPackedCandidates6WithSlots, words] using member
  rcases (mem_packedUnitAtTwoForModelSparse_append Strands6.model Strands6.loops_le_one
    Strands6.capLoop_fixed conforms w).mp combined with left | right
  · exact List.all_eq_true.mp first w left
  · exact List.all_eq_true.mp last w right

/-- Check one interval of the signings of an unsigned order. -/
def signedPackedCandidates6WithSlotsSlice (r : List Nat) (hints : List LoweringHint)
    (width slice : Nat) : List (BraidWord 5) :=
  let words := signingInputsWithSlots 5 r hints
  packedUnitAtTwoForModelSparse Strands6.model (decodeIndices 5 r)
    ((words.drop (width * slice)).take width)

theorem signedPackedCandidates6WithSlots_all_of_slices (r : List Nat) (hints : List LoweringHint)
    (width count : Nat) (positive : 0 < width)
    (bounded : (signingInputsWithSlots 5 r hints).length ≤ width * count)
    (finish : BraidWord 5 → Bool)
    (checked : (List.range count).all (fun i =>
      (signedPackedCandidates6WithSlotsSlice r hints width i).all finish) = true) :
    (signedPackedCandidates6WithSlots r hints).all finish = true := by
  let words := signingInputsWithSlots 5 r hints
  have conforms : ∀ w ∈ words, w.map Crossing.index = decodeIndices 5 r :=
    fun _ listed => signingsAvoidingSlots_indices (List.mem_filter.mp listed).1
  apply List.all_eq_true.mpr
  intro w member
  have residue := (mem_packedUnitAtTwoForModelSparse_iff Strands6.model Strands6.loops_le_one
    Strands6.capLoop_fixed conforms w).mp member
  obtain ⟨index, location⟩ := List.mem_iff_getElem?.mp residue.1
  have below : index < (signingInputsWithSlots 5 r hints).length :=
    (List.getElem?_eq_some_iff.mp location).choose
  let i := index / width
  have inRange : i ∈ List.range count := by
    apply List.mem_range.mpr
    rw [show i = index / width from rfl, Nat.div_lt_iff_lt_mul positive, Nat.mul_comm]
    exact Nat.lt_of_lt_of_le below bounded
  have inSlice : w ∈ (words.drop (width * i)).take width := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨index % width, ?_⟩
    rw [List.getElem?_take, ite_eq_left (Nat.mod_lt index positive), List.getElem?_drop,
      show width * i + index % width = index from Nat.div_add_mod index width]
    exact location
  have inPacked : w ∈ signedPackedCandidates6WithSlotsSlice r hints width i :=
    (mem_packedUnitAtTwoForModelSparse_iff Strands6.model Strands6.loops_le_one Strands6.capLoop_fixed
      (fun v listed => conforms v (List.mem_of_mem_drop (List.mem_of_mem_take listed))) w).mpr
      ⟨inSlice, residue.2⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp checked i inRange) w inPacked

/-- Apply a shortening test before packing signings for the matching transfer. -/
def remainingSignedPackedCandidates6 (r : List Nat) (hints : List LoweringHint)
    (shortens : BraidWord 5 → Bool) : List (BraidWord 5) :=
  packedUnitAtTwoForModelSparse Strands6.model (decodeIndices 5 r)
    ((signingInputsWithSlots 5 r hints).filter fun w => !shortens w)

theorem mem_remainingSignedPackedCandidates6 {r : List Nat} {hints : List LoweringHint}
    {shortens : BraidWord 5 → Bool} {w : BraidWord 5} (member : w ∈ signedCandidates 5 r hints)
    (miss : shortens w = false) : w ∈ remainingSignedPackedCandidates6 r hints shortens := by
  obtain ⟨eligible,unit⟩ := mem_signingInputsWithSlots member
  rw [remainingSignedPackedCandidates6, packedUnitAtTwoForModelSparse_eq]
  refine mem_packedUnitAtTwoForModel_of_unitAtTwo Strands6.model Strands6.loops_le_one
    Strands6.capLoop_fixed ?_ (List.mem_filter.mpr ⟨eligible, by simp [miss]⟩) unit
  intro v listed
  exact signingsAvoidingSlots_indices (List.mem_filter.mp (List.mem_filter.mp listed).1).1

private theorem detect_shorter_or_signed_of_checks (w : BraidWord n)
    (detectShorter : ∀ a : Braid, a.word.length < w.length → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (positive : firstPositive w = true) (ends : checkEnds w = true)
    (hints : List LoweringHint) (hintsPass : noApplicableHints w hints = true) :
    IsUnknot ⟨n,w⟩ ∨ w ∈ signedCandidates n (unsigned w) hints := by
  have shorten (small : Braid) (size : small.word.length < w.length) (move : MarkovEquivalent ⟨n,w⟩ small) :
      IsUnknot ⟨n,w⟩ :=
    move.trans (detectShorter small size (SingletonCut.isKnot_of_markov move knot)
      ((jonesCoefficient_markov move).symm.trans unit))
  rcases BoundaryDouble.singletonBoundaryArcsPass_or_shorten w with arcs | ⟨small,size,move⟩
  · rcases signed_or_cancel w with signed | ⟨small,size,move⟩
    · rcases seam_or_cancel w with seam | ⟨small,size,move⟩
      · exact .inr (by simp [signedCandidates, signingChecks, TwelveCrossing.decode_unsigned, List.mem_filter,
          signed, positive, seam, ends, arcs, hintsPass, matchingTest_of_unit w unit])
      · exact .inl (shorten ⟨n,small⟩ (by change small.length < w.length; omega) move)
    · exact .inl (shorten ⟨n,small⟩ (by change small.length < w.length; omega) move.markov)
  · exact .inl (shorten small (by omega) move)

/-- Restrict the signing of an unsigned order, using detection at shorter length
to discharge the cancellation and singleton cases. -/
theorem detect_shorter_or_signed (w : BraidWord n)
    (detectShorter : ∀ a : Braid, a.word.length < w.length → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (least : IsLeastNormal w) (positive : firstPositive w = true) (ends : ShortBoundarySigns ⟨n,w⟩)
    (hints : List LoweringHint) (checked : hints.all (checkLoweringHint (decodeIndices n (unsigned w))) = true) :
    IsUnknot ⟨n,w⟩ ∨ w ∈ signedCandidates n (unsigned w) hints :=
  detect_shorter_or_signed_of_checks w detectShorter knot unit positive (checkEnds_of_constraints w ends)
    hints (noApplicableHints_of_least w least hints (by simpa only [TwelveCrossing.decode_unsigned] using checked))

/-- Without lowering hints, the run and boundary checks do not require a least order. -/
theorem detect_shorter_or_signed_without_hints (w : BraidWord n)
    (detectShorter : ∀ a : Braid, a.word.length < w.length → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (positive : firstPositive w = true) (ends : checkEnds w = true) :
    IsUnknot ⟨n,w⟩ ∨ w ∈ signedCandidates n (unsigned w) [] :=
  detect_shorter_or_signed_of_checks w detectShorter knot unit positive ends [] rfl

private theorem mirror_with_positive_head (w : BraidWord n)
    (negative : firstPositive w ≠ true) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    firstPositive (w.map Crossing.mirror) = true ∧ IsKnot (Braid.mirror ⟨n,w⟩) ∧
      jonesCoefficient (Braid.mirror ⟨n,w⟩) = oneCoefficient := by
  have positive : firstPositive (w.map Crossing.mirror) = true := by
    cases w with
    | nil => simp [firstPositive] at negative
    | cons h tail =>
      cases hs : h.sign <;> simp_all [firstPositive,Crossing.mirror,Sign.flip]
  refine ⟨positive,?_,?_⟩
  · rw [CoxeterBraid.isKnot_iff_closureCount,Braid.indices_mirror]
    exact (CoxeterBraid.isKnot_iff_closureCount ⟨n,w⟩).mp knot
  · funext e
    rw [show jonesCoefficient (Braid.mirror ⟨n,w⟩) e = jonesCoefficient ⟨n,w⟩ (-e) from
      ThreeStrand.jonesCoefficient_mirror w e]
    simp [unit,oneCoefficient]

/-- Select a positive first sign by mirroring if necessary, retaining the unsigned order. -/
theorem positive_mirror_representative_withEnds (w : BraidWord n)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ∃ v : BraidWord n, unsigned v = unsigned w ∧ firstPositive v = true ∧ IsKnot ⟨n,v⟩ ∧
      jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) ∧
      checkEnds v = checkEnds w := by
  by_cases positive : firstPositive w = true
  · exact ⟨w,rfl,positive,knot,unit,Iff.rfl,rfl⟩
  · obtain ⟨head,mirrorKnot,mirrorUnit⟩ := mirror_with_positive_head w positive knot unit
    exact ⟨w.map Crossing.mirror,unsigned_mirror ⟨n,w⟩,head,mirrorKnot,mirrorUnit,
      (isUnknot_mirror_iff ⟨n,w⟩).symm,checkEnds_mirror w⟩

theorem positive_mirror_representative (w : BraidWord n)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ∃ v : BraidWord n, unsigned v = unsigned w ∧ firstPositive v = true ∧ IsKnot ⟨n,v⟩ ∧
      jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  obtain ⟨v,form,positive,vKnot,vUnit,equiv,_⟩ := positive_mirror_representative_withEnds w knot unit
  exact ⟨v,form,positive,vKnot,vUnit,equiv⟩

/-- Choose between a word and its mirror before checking the signs of its
unsigned order. The choice preserves the knot and Jones conditions. -/
theorem detect_shorter_or_signed_up_to_mirror (w : BraidWord n)
    (detectShorter : ∀ a : Braid, a.word.length < w.length → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (least : IsLeastNormal w) (ends : ShortBoundarySigns ⟨n,w⟩)
    (hints : List LoweringHint) (checked : hints.all (checkLoweringHint (decodeIndices n (unsigned w))) = true) :
    IsUnknot ⟨n,w⟩ ∨ ∃ v ∈ signedCandidates n (unsigned w) hints,
      IsKnot ⟨n,v⟩ ∧ jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  by_cases positive : firstPositive w = true
  · rcases detect_shorter_or_signed w detectShorter knot unit least positive ends hints checked with done | listed
    · exact .inl done
    · exact .inr ⟨w,listed,knot,unit,Iff.rfl⟩
  let a : Braid := ⟨n,w⟩
  let mirror := w.map Crossing.mirror
  have sameOrder : unsigned mirror = unsigned w := unsigned_mirror a
  obtain ⟨mirrorPositive,mirrorKnot,mirrorUnit⟩ := mirror_with_positive_head w positive knot unit
  have sameLength : mirror.length = w.length := List.length_map _
  rcases detect_shorter_or_signed mirror (by simpa only [sameLength] using detectShorter)
      mirrorKnot mirrorUnit (TwelveCrossing.least_normal_mirror w least) mirrorPositive
      (boundary_mirror a ends) hints (by simpa only [sameOrder] using checked) with done | listed
  · exact .inl ((isUnknot_mirror_iff a).mp done)
  · exact .inr ⟨mirror,sameOrder ▸ listed,mirrorKnot,mirrorUnit,(isUnknot_mirror_iff a).symm⟩

/-- Choose checked lowering hints for the profile and unsigned order of a core. -/
theorem reduce_thirteen_using_profile_hints (hints : Nat → List Nat → List Nat → List LoweringHint)
    (checked : ∀ n, (n = 3 ∨ n = 5) → ∀ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n),
      ∀ r ∈ ordersFor n p, (hints n p r).all (checkLoweringHint (decodeIndices n r)) = true)
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧ ∃ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n),
      ∃ r ∈ ordersFor n p, ∃ w ∈ signedCandidates n r (hints n p r), IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_thirteen_to_unsigned_orders b length knot unit with done |
    ⟨⟨n,w⟩,width,size,order,least,wKnot,wUnit,ends,equiv⟩
  · exact .inl done
  · obtain ⟨p,profile,order⟩ := List.mem_flatMap.mp order
    have wordSize : w.length = 13 := size
    rcases detect_shorter_or_signed_up_to_mirror w
        (fun a bound => TwelveCrossing.detects_for_word_length_le_twelve a (by omega))
        wKnot wUnit least ends (hints n p (unsigned w)) (checked n width p profile _ order) with
      done | ⟨v,listed,vKnot,vUnit,vSame⟩
    · exact .inl (equiv.mpr done)
    · exact .inr ⟨n,width,p,profile,_,order,v,listed,vKnot,vUnit,equiv.trans vSame⟩

/-- Checked lowering hints preserve completeness of the signed cover. -/
theorem reduce_thirteen_using_hints (hints : Nat → List Nat → List LoweringHint)
    (checked : ∀ n, (n = 3 ∨ n = 5) → ∀ r ∈ unsignedOrders n (13-2*n),
      (hints n r).all (checkLoweringHint (decodeIndices n r)) = true)
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧ ∃ r ∈ unsignedOrders n (13-2*n),
      ∃ w ∈ signedCandidates n r (hints n r), IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_thirteen_using_profile_hints (fun n _ => hints n)
      (fun n width p profile r order => checked n width r (List.mem_flatMap.mpr ⟨p,profile,order⟩))
      b length knot unit with done | ⟨n,width,p,profile,r,order,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · exact .inr ⟨n,width,r,List.mem_flatMap.mpr ⟨p,profile,order⟩,w,eligible,wKnot,wUnit,equiv⟩

end Jones.ThirteenCrossing
