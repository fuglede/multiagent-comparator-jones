import Proofs.FourteenCrossingOrderCover
import Proofs.MatchingTable7
import Proofs.ThirteenCrossingSignedCover
import Proofs.ProjectionSymmetryReplay

/-! Signed covers for the five- and seven-strand fourteen-crossing cores. -/

namespace Jones.FourteenCrossing

open AdjacentProjection BoundaryMatchingTransfer OverlapPartition SingletonCut ThirteenCrossing

private def pack (model : Model n (Fin size)) (order : List Nat) (hints : List LoweringHint) : List (BraidWord n) :=
  packedUnitAtTwoForModelSparse model (decodeIndices n order) (signedCandidatesWithSlots n order hints)

/-- Apply the packed Jones trace to the signings that survive the checked lowering hints. -/
def signedPackedCandidates (n : Nat) (order : List Nat) (hints : List LoweringHint) : List (BraidWord n) :=
  match n with
  | 4 => pack Strands5.model order hints
  | 6 => pack Strands7.packedModel order hints
  | n => signedCandidatesWithSlots n order hints

private theorem mem_inputs_of_pack (model : Model n (Fin size))
    (loops : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (fixed : ∀ m i, (model.appendSmoothing m (i,true)).1 ≠ 0 → (model.appendSmoothing m (i,true)).2 = m)
    {r : List Nat} {hints : List LoweringHint} {w : BraidWord n} (member : w ∈ pack model r hints) :
    w ∈ signedCandidatesWithSlots n r hints := by
  exact ((mem_packedUnitAtTwoForModelSparse_iff model loops fixed
    (fun _ listed => signedCandidatesWithSlots_indices listed) w).mp member).1

theorem mem_signedPackedCandidates_inputs (width : n = 4 ∨ n = 6)
    {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord n} (member : w ∈ signedPackedCandidates n r hints) :
    w ∈ signedCandidatesWithSlots n r hints := by
  rcases width with rfl | rfl
  · exact mem_inputs_of_pack Strands5.model Strands5.loops_le_one Strands5.capLoop_fixed member
  · change w ∈ pack Strands7.packedModel r hints at member
    rw [Strands7.packedModel_eq] at member
    exact mem_inputs_of_pack Strands7.model Strands7.loops_le_one Strands7.capLoop_fixed member

theorem mem_signedPackedCandidates_seven_withoutHints {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord 6} (member : w ∈ signedPackedCandidates 6 r hints) :
    w ∈ signedPackedCandidates 6 r [] := by
  change w ∈ pack Strands7.packedModel r hints at member
  change w ∈ pack Strands7.packedModel r []
  rw [pack, Strands7.packedModel_eq] at member ⊢
  have con (hs : List LoweringHint) (v : BraidWord 6) (hv : v ∈ signedCandidatesWithSlots 6 r hs) :
      v.map Crossing.index = decodeIndices 6 r := signedCandidatesWithSlots_indices hv
  obtain ⟨signing, passes⟩ := (mem_packedUnitAtTwoForModelSparse_iff Strands7.model
    Strands7.loops_le_one Strands7.capLoop_fixed (con hints) w).mp member
  exact (mem_packedUnitAtTwoForModelSparse_iff Strands7.model Strands7.loops_le_one
    Strands7.capLoop_fixed (con []) w).mpr ⟨mem_signedCandidatesWithSlots_withoutHints signing, passes⟩

private theorem mem_packed_of_unit (model : Model n (Fin size))
    (vertical : ∀ m i, model.appendSmoothing m (i,false) = (0,m))
    (closes : ∀ m, model.closes m ≤ n + 1)
    (loops : ∀ m i, (model.appendSmoothing m (i,true)).1 ≤ 1)
    (fixed : ∀ m i, (model.appendSmoothing m (i,true)).1 ≠ 0 → (model.appendSmoothing m (i,true)).2 = m)
    {order : List Nat} {hints : List LoweringHint} {w : BraidWord n}
    (signing : w ∈ signedCandidates n order hints) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    w ∈ pack model order hints := by
  rw [pack,packedUnitAtTwoForModelSparse_eq]
  exact mem_packedUnitAtTwoForModel_of_unitAtTwo model loops fixed
    (fun _ listed => signedCandidatesWithSlots_indices listed)
    (mem_signedCandidatesWithSlots_of_mem signing) (unitAtTwo_of_unit model vertical closes loops w unit)

theorem mem_signedPackedCandidates_of_unit (width : n = 4 ∨ n = 6)
    {order : List Nat} {hints : List LoweringHint} {w : BraidWord n}
    (signing : w ∈ signedCandidates n order hints) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    w ∈ signedPackedCandidates n order hints := by
  rcases width with rfl | rfl
  · exact mem_packed_of_unit Strands5.model Strands5.vertical Strands5.closes_le Strands5.loops_le_one
      Strands5.capLoop_fixed signing unit
  · change w ∈ pack Strands7.packedModel order hints
    rw [Strands7.packedModel_eq]
    exact mem_packed_of_unit Strands7.model Strands7.vertical Strands7.closes_le Strands7.loops_le_one
      Strands7.capLoop_fixed signing unit

private theorem unsigned_of_signing {w : BraidWord n} {source : List Nat} {hints : List LoweringHint}
    (input : w ∈ signedCandidatesWithSlots n source hints) (bound : ∀ i ∈ source, i < n) :
    unsigned w = source := by
  have mapped := congrArg (List.map Fin.val) (signedCandidatesWithSlots_indices input)
  simpa only [unsigned,List.map_map,Function.comp_def,val_decodeIndices n source bound] using mapped

/-- Transport a packed signing to a new unsigned order by a checked sequence of
head-preserving cycles. Any failed run or boundary test gives a shorter representative. -/
theorem transport_packedSigning (width : n = 4 ∨ n = 6)
    {source target : List Nat} {edits : List HeadCycle} {hints : List LoweringHint}
    (bound : ∀ i ∈ source, i < n) (length : source.length ≤ 14)
    (accepted : replayHeadCycles edits source = some target)
    {w : BraidWord n} (eligible : w ∈ signedPackedCandidates n source hints)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    IsUnknot ⟨n,w⟩ ∨ ∃ v ∈ signedPackedCandidates n target [],
      IsKnot ⟨n,v⟩ ∧ jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩ := by
  have input := mem_signedPackedCandidates_inputs width eligible
  have start := unsigned_of_signing input bound
  obtain ⟨v,targetEq,perm,head,move⟩ := replayHeadCycles_sound edits w target (start ▸ accepted)
  obtain ⟨positive,ends⟩ := signedCandidatesWithSlots_endChecks input
  have vPositive : firstPositive v = true := by
    have test (u : BraidWord n) : firstPositive u = u.head?.all (fun c => c.sign == .positive) := by
      cases u <;> rfl
    rwa [test v, head, ← test w]
  have vKnot := isKnot_of_markov move knot
  have vUnit := (jonesCoefficient_markov move).symm.trans unit
  have vLength : v.length ≤ 14 := by
    rw [perm.length_eq]
    rw [← start] at length
    simpa only [unsigned,List.length_map] using length
  rcases detect_shorter_or_signed_without_hints v
      (fun a less => detects_for_word_length_le_thirteen a (by omega))
      vKnot vUnit vPositive ((checkEnds_perm perm).trans ends) with done | signing
  · exact .inl (move.trans done)
  · rw [targetEq] at signing
    exact .inr ⟨v,mem_signedPackedCandidates_of_unit width signing vUnit,vKnot,vUnit,move⟩

/-- Transport a signed candidate by a checked symmetry replay and choose
a positive first sign at its destination. -/
theorem transport_packedSigning_by_symmetry (width : n = 4 ∨ n = 6)
    {source target : List Nat} {edits : List SymmetryMove} {hints : List LoweringHint}
    (bound : ∀ i ∈ source, i < n) (length : source.length ≤ 14)
    (accepted : replaySymmetry n edits source = some target)
    {w : BraidWord n} (eligible : w ∈ signedPackedCandidates n source hints)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    IsUnknot ⟨n,w⟩ ∨ ∃ v ∈ signedPackedCandidates n target [],
      IsKnot ⟨n,v⟩ ∧ jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  have input := mem_signedPackedCandidates_inputs width eligible
  have start := unsigned_of_signing input bound
  have ends := (signedCandidatesWithSlots_endChecks input).2
  obtain ⟨u,order,size,uKnot,uUnit,move,uEnds⟩ :=
    replaySymmetry_sound_withEnds edits w target (start ▸ accepted) knot unit
  obtain ⟨v,mirrorOrder,positive,vKnot,vUnit,mirror,vEnds⟩ :=
    positive_mirror_representative_withEnds u uKnot uUnit
  have targetEq := mirrorOrder.trans order
  have sameLength : v.length = u.length := by
    simpa only [unsigned,List.length_map] using congrArg List.length mirrorOrder
  have vLength : v.length ≤ 14 := by
    rw [sameLength,size]
    rw [← start] at length
    simpa only [unsigned,List.length_map] using length
  have same := move.trans mirror
  rcases detect_shorter_or_signed_without_hints v
      (fun a less => detects_for_word_length_le_thirteen a (by omega))
      vKnot vUnit positive (vEnds.trans (uEnds.trans ends)) with done | signing
  · exact .inl (same.mpr done)
  · rw [targetEq] at signing
    exact .inr ⟨v,mem_signedPackedCandidates_of_unit width signing vUnit,vKnot,vUnit,same⟩

/-- Every unresolved fourteen-crossing knot with unit Jones coefficients has a
representative in the packed cover for a listed multiplicity profile and order. -/
theorem reduce_to_packed_signings_avoiding_with_minimum (excluded : Nat → List Nat → Prop)
    (exclusion : ∀ {n} (w : BraidWord n), IsLeastNormal w → IsLeastDetectionOrder w →
      IsKnot ⟨n,w⟩ → jonesCoefficient ⟨n,w⟩ = oneCoefficient → ¬ excluded n (unsigned w))
    (hints : Nat → List Nat → List Nat → List LoweringHint)
    (checked : ∀ n, (n = 4 ∨ n = 6) → ∀ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n),
      ∀ r ∈ ordersFor n p, (hints n p r).all (checkLoweringHint (decodeIndices n r)) = true)
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧ ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n),
      ∃ r ∈ ordersFor n p, ¬ excluded n r ∧ ∃ w ∈ signedPackedCandidates n r (hints n p r), IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_unsigned_orders_with_minimum b length knot unit with done |
    ⟨⟨n,w⟩,size,width,orders,least,minimum,ends,wKnot,wUnit,equiv⟩
  · exact .inl done
  obtain ⟨p,profile,order⟩ := List.mem_flatMap.mp orders
  have wordSize : w.length = 14 := size
  rcases detect_shorter_or_signed_up_to_mirror w
      (fun a bound => detects_for_word_length_le_thirteen a (by omega))
      wKnot wUnit least ends (hints n p (unsigned w)) (checked n width p profile _ order) with
    done | ⟨v,listed,vKnot,vUnit,vSame⟩
  · exact .inl (equiv.mpr done)
  have packed := mem_signedPackedCandidates_of_unit width listed vUnit
  exact .inr ⟨n,width,p,profile,_,order,exclusion w least minimum wKnot wUnit,v,packed,vKnot,vUnit,equiv.trans vSame⟩

theorem reduce_to_packed_signings_avoiding (excluded : Nat → List Nat → Prop)
    (exclusion : ∀ {n} (w : BraidWord n), IsLeastNormal w → ¬ excluded n (unsigned w))
    (hints : Nat → List Nat → List Nat → List LoweringHint)
    (checked : ∀ n, (n = 4 ∨ n = 6) → ∀ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n),
      ∀ r ∈ ordersFor n p, (hints n p r).all (checkLoweringHint (decodeIndices n r)) = true)
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧ ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n),
      ∃ r ∈ ordersFor n p, ¬ excluded n r ∧ ∃ w ∈ signedPackedCandidates n r (hints n p r), IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) :=
  reduce_to_packed_signings_avoiding_with_minimum excluded
    (fun w least _ _ _ => exclusion w least) hints checked b length knot unit

theorem reduce_to_packed_signings (hints : Nat → List Nat → List Nat → List LoweringHint)
    (checked : ∀ n, (n = 4 ∨ n = 6) → ∀ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n),
      ∀ r ∈ ordersFor n p, (hints n p r).all (checkLoweringHint (decodeIndices n r)) = true)
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧ ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n),
      ∃ r ∈ ordersFor n p, ∃ w ∈ signedPackedCandidates n r (hints n p r), IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_packed_signings_avoiding (fun _ _ => False) (fun _ _ => id)
      hints checked b length knot unit with done |
    ⟨n,width,p,profile,r,order,_,w,packed,wKnot,wUnit,equiv⟩
  · exact .inl done
  · exact .inr ⟨n,width,p,profile,r,order,w,packed,wKnot,wUnit,equiv⟩

end Jones.FourteenCrossing
