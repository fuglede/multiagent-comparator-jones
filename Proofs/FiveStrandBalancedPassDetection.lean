import Proofs.FiveStrandBalancedPass
import Proofs.MatchingJonesEvaluation

/-!
# Jones detection for all balanced five-strand four-pass words

A bit mask certifies coverage by the rotations, mirrors, and reflections
of 118 sign representatives. The earlier opposite-pass theorem treats
40 of them. A packed matching filter and fixed-width Artin replays treat
the remaining representatives.
-/

namespace Jones.FiveStrandBalancedPass

open BoundaryMatchingTransfer

private def oppositeCodes : List Nat := [
  0, 2, 3, 5, 12, 14, 15, 17, 18, 20,
  21, 23, 30, 32, 33, 35, 74, 75, 77, 84,
  87, 89, 90, 92, 95, 102, 104, 105, 111, 113,
  120, 123, 128, 131, 138, 140, 185, 195, 200, 210
]

private def batches : List (List Nat) := [
  [1, 6, 7, 8, 9, 10, 11, 13],
  [19, 31, 37, 38, 39, 40, 41, 42],
  [43, 44, 45, 46, 47, 48, 49, 51],
  [52, 53, 54, 55, 56, 58, 59, 60],
  [61, 62, 63, 64, 65, 66, 67, 68],
  [69, 70, 73, 79, 82, 85, 91, 103],
  [109, 115, 118, 121, 127, 139, 181, 187],
  [190, 193, 199, 211, 217, 220, 223, 226],
  [229, 232, 235, 238, 241, 244, 247, 250],
  [259, 262, 277, 280, 370, 385]
]

private def replayData : List (List Nat × List (BraidReduction.Edit 4)) := [
  ([1, 49, 139],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .cycle 5, .braid 0 0 1, .cycle 2,
     .braid 0 0 1, .cycle 2, .cancel 0 2, .cycle 5, .braid 0 0 1,
     .cycle 2, .cancel 0 2]),
  ([6],
    [.cycle 7, .braid 1 1 3, .cycle 3, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 4, .braid 0 0 1,
     .cycle 14, .cancel 0 1, .cycle 13, .braid 0 0 0, .cycle 10,
     .cancel 2 3, .cycle 8, .braid 0 1 1, .cycle 8, .cancel 0 3]),
  ([8],
    [.cycle 3, .braid 1 1 3, .cycle 14, .braid 0 0 0, .cycle 13,
     .braid 0 0 1, .cycle 13, .cancel 0 2, .braid 0 0 2, .cycle 2,
     .braid 0 0 1, .cycle 10, .braid 0 0 0, .cycle 2, .cancel 0 1,
     .braid 0 0 3]),
  ([13],
    [.braid 0 0 2, .cycle 13, .braid 0 0 1, .cycle 13, .braid 0 0 1,
     .cycle 13, .cancel 0 2, .cycle 3, .braid 1 1 3, .cycle 3,
     .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 11, .braid 0 0 1,
     .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1]),
  ([19],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .braid 0 0 2, .cycle 2, .braid 0 0 1,
     .cycle 11, .braid 0 0 1, .cycle 12, .cancel 0 1, .cycle 2,
     .braid 0 0 0, .cycle 8, .cancel 0 3]),
  ([31, 226],
    [.braid 0 0 2, .cycle 13, .braid 0 0 1, .cycle 13, .braid 0 0 1,
     .cycle 13, .cancel 0 2, .cycle 3, .braid 1 1 3, .cycle 12,
     .braid 0 0 0, .cycle 12, .cancel 0 1, .braid 0 0 1]),
  ([37, 127],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .cycle 5, .braid 0 0 1, .cycle 2,
     .braid 0 0 1, .cycle 2, .cancel 0 2, .cycle 6, .braid 0 1 2]),
  ([48],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 9, .braid 0 0 1, .cycle 2, .braid 0 0 1, .cycle 2,
     .cancel 0 2, .braid 0 0 3, .cycle 2, .braid 0 0 2, .cycle 11,
     .braid 0 0 1, .cycle 12, .cancel 0 1, .cycle 2, .braid 0 0 0]),
  ([55],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .cycle 5, .braid 0 0 1, .cycle 2,
     .braid 0 0 1, .cycle 2, .braid 1 1 3, .cycle 5, .braid 0 0 0,
     .cycle 11, .cancel 0 2, .cycle 4, .braid 0 1 2, .cycle 4,
     .braid 0 0 0, .cycle 10, .cancel 0 1]),
  ([67],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .cycle 5, .braid 0 0 1, .cycle 2,
     .braid 0 0 1, .cycle 9, .braid 0 0 1, .cycle 2, .cancel 0 2,
     .cycle 3, .braid 1 1 3, .cycle 10, .braid 0 0 0, .cycle 10,
     .cancel 0 1]),
  ([68],
    [.cycle 3, .braid 1 1 3, .cycle 14, .braid 0 0 0, .cycle 13,
     .braid 0 0 1, .cycle 13, .cancel 0 2, .cycle 3, .braid 1 1 2,
     .cycle 12, .braid 0 0 0, .cycle 12, .cancel 0 1, .braid 0 0 1]),
  ([109],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .braid 0 0 2, .cycle 2, .braid 0 0 1,
     .cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 1, .cycle 2,
     .braid 0 0 0, .cycle 7, .braid 0 0 0, .cycle 12, .braid 0 0 0,
     .cycle 11, .cancel 0 2, .cycle 1, .braid 0 0 1, .cycle 10,
     .cancel 0 1]),
  ([121],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .braid 0 0 2, .cycle 2, .braid 0 0 1,
     .cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 1, .cycle 9,
     .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1,
     .braid 0 0 3]),
  ([223],
    [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
     .cycle 2, .cancel 0 0, .braid 0 0 2, .cycle 2, .braid 0 0 1,
     .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 5,
     .braid 0 0 1, .cycle 10, .cancel 0 1])
]

private def words (codes : List Nat) : List (BraidWord 4) := codes.map (word ∘ decode)

private def hasReplay (w : BraidWord 4) : Bool :=
  replayData.any fun group => group.1.any fun n => w == word (decode n)

private theorem replays_checked :
    replayData.all (fun group => group.1.all fun n =>
      BraidReduction.checkTo (word (decode n)) FiveStrandSignedPass.covered group.2) = true := by
  decide +kernel

private theorem detects_of_replay {x : Codes} (recipe : hasReplay (word x) = true) : Detects x := by
  intro unit
  obtain ⟨group, member, found⟩ := List.any_eq_true.mp recipe
  obtain ⟨n, listed, same⟩ := List.any_eq_true.mp found
  have sameWord := beq_iff_eq.mp same
  have accepted := List.all_eq_true.mp (List.all_eq_true.mp replays_checked group member) n listed
  rw [← sameWord] at accepted
  obtain ⟨target,move,goal⟩ := BraidReduction.checkTo_sound accepted
  exact move.trans (FiveStrandSignedPass.covered_detects goal
    (SingletonCut.isKnot_of_markov move (isKnot x)) ((jonesCoefficient_markov move).symm.trans unit))

set_option maxHeartbeats 4000000 in
private theorem packed_coverage : batches.all (fun batch =>
    (packedUnitAtTwoFor FiveStrandSignedPass.indexOrder (words batch)).all hasReplay) = true := by
  decide +kernel

private theorem detects_of_batch {n : Nat} (listed : n ∈ batches.flatten) : Detects (decode n) := by
  intro unit
  obtain ⟨batch,member,inBatch⟩ := List.mem_flatten.mp listed
  have screen := unitAtTwo_of_unit Strands5.model Strands5.vertical Strands5.closes_le
    Strands5.loops_le_one (word (decode n)) unit
  have fits : ∀ w ∈ words batch, w.map Crossing.index = FiveStrandSignedPass.indexOrder := by
    intro w inWords
    obtain ⟨other,_,rfl⟩ := List.mem_map.mp inWords
    exact word_indices (decode other)
  have eligible := mem_packedUnitAtTwoFor_of_unitAtTwo fits (List.mem_map_of_mem inBatch) screen
  have replay := List.all_eq_true.mp (List.all_eq_true.mp packed_coverage batch member) _ eligible
  exact detects_of_replay replay unit

private theorem opposite_checked : oppositeCodes.all (fun n => isOppositePassFamily (decode n)) = true := by
  decide +kernel

private def coverCodes : List Nat :=
  (oppositeCodes ++ batches.flatten).flatMap fun n => (orbit (decode n)).map encode

private def bitMask : List Nat → Nat
  | [] => 0
  | n :: rest => bitMask rest ||| 2^n

private theorem testBit_bitMask (codes : List Nat) (i : Nat) :
    (bitMask codes).testBit i = true ↔ i ∈ codes := by
  induction codes with
  | nil => simp [bitMask]
  | cons n rest ih =>
    rw [bitMask, Nat.testBit_or, Bool.or_eq_true_iff, ih, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    simp only [or_comm, eq_comm]

set_option maxHeartbeats 4000000 in
private theorem coverMask_checked : bitMask coverCodes = 2^1296-1 := by
  decide +kernel

/-- The Jones polynomial detects the unknot for all 1,296 balanced sign columns. -/
theorem detects (x : Codes) : Detects x := by
  have covered : encode x ∈ coverCodes := by
    apply (testBit_bitMask coverCodes (encode x)).mp
    simp only [coverMask_checked, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, encode_lt]
  obtain ⟨n, listed, encoded⟩ := List.mem_flatMap.mp covered
  obtain ⟨y, inOrbit, same⟩ := List.mem_map.mp encoded
  have equal : y = x := by
    simpa only [decode_encode] using congrArg decode same
  have detectsRepresentative : Detects (decode n) := by
    rcases List.mem_append.mp listed with opposite | new
    · exact detects_of_oppositePassFamily (List.all_eq_true.mp opposite_checked n opposite)
    · exact detects_of_batch new
  exact equal ▸ (detects_iff_of_orbit inOrbit).mpr detectsRepresentative

/-- Detection for an arbitrary signing of the four passes with two positive signs per generator. -/
theorem detects_of_balanced (signs : Fin 4 → Fin 4 → Bool)
    (balanced : ∀ i, (List.finRange 4).countP (signs i) = 2)
    (unit : jonesCoefficient ⟨4,signedWord signs⟩ = oneCoefficient) : IsUnknot ⟨4,signedWord signs⟩ := by
  obtain ⟨x, rfl⟩ := exists_codes_of_balanced signs balanced
  rw [← word_eq_signedWord] at unit ⊢
  exact detects x unit

end Jones.FiveStrandBalancedPass
