import Proofs.FourteenCrossingOrderCover
import Proofs.MatchingTable7
import Proofs.ThirteenCrossingSignedCover

/-! Signed covers for the five- and seven-strand fourteen-crossing cores. -/

namespace Jones.FourteenCrossing

open AdjacentProjection BoundaryMatchingTransfer ThirteenCrossing

private def pack (model : Model n (Fin size)) (order : List Nat) (hints : List LoweringHint) : List (BraidWord n) :=
  packedUnitAtTwoForModelSparse model (decodeIndices n order) (signedCandidatesWithSlots n order hints)

/-- Apply the packed Jones trace to the signings that survive the checked lowering hints. -/
def signedPackedCandidates (n : Nat) (order : List Nat) (hints : List LoweringHint) : List (BraidWord n) :=
  match n with
  | 4 => pack Strands5.model order hints
  | 6 => pack Strands7.packedModel order hints
  | n => signedCandidatesWithSlots n order hints

theorem mem_signedPackedCandidates_seven_inputs {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord 6} (member : w ∈ signedPackedCandidates 6 r hints) :
    w ∈ signedCandidatesWithSlots 6 r hints := by
  change w ∈ pack Strands7.packedModel r hints at member
  rw [pack, Strands7.packedModel_eq] at member
  exact ((mem_packedUnitAtTwoForModelSparse_iff Strands7.model Strands7.loops_le_one
    Strands7.capLoop_fixed (fun _ listed => signedCandidatesWithSlots_indices listed) w).mp member).1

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

theorem mem_signedPackedCandidates_seven_of_unit {order : List Nat} {hints : List LoweringHint}
    {w : BraidWord 6} (signing : w ∈ signedCandidates 6 order hints)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : w ∈ signedPackedCandidates 6 order hints := by
  change w ∈ pack Strands7.packedModel order hints
  rw [Strands7.packedModel_eq]
  exact mem_packed_of_unit Strands7.model Strands7.vertical Strands7.closes_le Strands7.loops_le_one
    Strands7.capLoop_fixed signing unit

/-- Every unresolved fourteen-crossing knot with unit Jones coefficients has a
representative in the packed cover for a listed multiplicity profile and order. -/
theorem reduce_to_packed_signings (hints : Nat → List Nat → List Nat → List LoweringHint)
    (checked : ∀ n, (n = 4 ∨ n = 6) → ∀ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n),
      ∀ r ∈ ordersFor n p, (hints n p r).all (checkLoweringHint (decodeIndices n r)) = true)
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧ ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n),
      ∃ r ∈ ordersFor n p, ∃ w ∈ signedPackedCandidates n r (hints n p r), IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_unsigned_orders b length knot unit with done |
    ⟨⟨n,w⟩,size,width,orders,least,ends,wKnot,wUnit,equiv⟩
  · exact .inl done
  obtain ⟨p,profile,order⟩ := List.mem_flatMap.mp orders
  have wordSize : w.length = 14 := size
  rcases detect_shorter_or_signed_up_to_mirror w
      (fun a bound => detects_for_word_length_le_thirteen a (by omega))
      wKnot wUnit least ends (hints n p (unsigned w)) (checked n width p profile _ order) with
    done | ⟨v,listed,vKnot,vUnit,vSame⟩
  · exact .inl (equiv.mpr done)
  have packed : v ∈ signedPackedCandidates n (unsigned w) (hints n p (unsigned w)) := by
    rcases width with rfl | rfl
    · exact mem_packed_of_unit Strands5.model Strands5.vertical Strands5.closes_le Strands5.loops_le_one
        Strands5.capLoop_fixed listed vUnit
    · exact mem_signedPackedCandidates_seven_of_unit listed vUnit
  exact .inr ⟨n,width,p,profile,_,order,v,packed,vKnot,vUnit,equiv.trans vSame⟩

end Jones.FourteenCrossing
