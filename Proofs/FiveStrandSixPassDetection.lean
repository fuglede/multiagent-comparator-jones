import Proofs.FiveStrandSixPassReplays

/-!
# Detection for six ascending passes with opposite signs in the final three

The matching test excludes 350 representatives. Each of the remaining
26 has a checked Markov path to the unknot. The kernel checks that the
orbits of these 376 representatives cover every triple of sign masks.
-/

namespace Jones.FiveStrandSixPass

open BoundaryMatchingTransfer

private def code (m : Masks) : Nat := 256*m.1.val + 16*m.2.1.val + m.2.2.val

private def ofCode (i : Fin 4096) : Masks :=
  (Fin.ofNat 16 (i.val/256), Fin.ofNat 16 (i.val/16), Fin.ofNat 16 i.val)

private theorem code_lt (m : Masks) : code m < 4096 := by
  have := m.1.isLt
  have := m.2.1.isLt
  have := m.2.2.isLt
  unfold code
  omega

private theorem code_injective {m n : Masks} (same : code m = code n) : m = n := by
  have := m.1.isLt
  have := m.2.1.isLt
  have := m.2.2.isLt
  have := n.1.isLt
  have := n.2.1.isLt
  have := n.2.2.isLt
  unfold code at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private def excludedCodes : List (Fin 4096) := [
  0, 1, 2, 3, 4, 5, 6, 10, 17, 18, 19, 20, 21, 22, 23,
  25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41,
  42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58,
  60, 61, 62, 65, 66, 68, 69, 70, 72, 73, 74, 76, 77, 81, 82,
  84, 85, 86, 89, 92, 96, 97, 98, 100, 102, 104, 105, 106, 108, 110,
  113, 114, 116, 118, 120, 122, 124, 126, 130, 134, 138, 144, 146, 150, 154,
  156, 162, 168, 170, 172, 176, 178, 184, 188, 196, 200, 204, 232, 240, 273,
  274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 289, 290, 291,
  292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 305, 306, 307, 308, 309,
  310, 311, 312, 313, 314, 315, 316, 317, 321, 322, 323, 324, 325, 326, 327,
  329, 330, 331, 332, 333, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346,
  347, 348, 349, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364,
  365, 369, 370, 371, 373, 374, 377, 379, 386, 387, 389, 390, 394, 396, 401,
  402, 403, 404, 405, 406, 408, 409, 410, 411, 412, 413, 418, 419, 421, 422,
  425, 426, 427, 428, 429, 433, 434, 435, 436, 437, 438, 440, 441, 442, 443,
  444, 445, 449, 450, 451, 452, 453, 454, 455, 457, 458, 459, 460, 461, 465,
  466, 467, 468, 469, 470, 473, 474, 475, 476, 477, 481, 546, 547, 548, 549,
  550, 553, 554, 555, 556, 562, 563, 564, 565, 566, 569, 570, 571, 572, 578,
  579, 581, 582, 586, 588, 594, 595, 596, 597, 598, 601, 603, 604, 610, 611,
  612, 613, 614, 617, 618, 619, 620, 658, 659, 660, 661, 662, 665, 666, 668,
  674, 675, 677, 678, 681, 682, 683, 684, 690, 691, 693, 694, 697, 706, 707,
  709, 710, 713, 714, 715, 716, 722, 819, 821, 822, 825, 851, 853, 854, 857,
  858, 867, 869, 870, 873, 917, 921, 931, 933, 963, 1365, 1366, 1369, 1381, 1382,
  1385, 1433, 1445, 1638, 1686
]

private def excludedMasks : List Masks := excludedCodes.map ofCode

private def excludedWords : List (BraidWord 4) := excludedMasks.map word

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem excluded_checked : packedUnitAtTwoFor indexOrder excludedWords = [] := by
  decide +kernel

private theorem not_unit_of_excluded {m : Masks} (member : m ∈ excludedMasks)
    (unit : jonesCoefficient (braid m) = oneCoefficient) : False := by
  have form : ∀ w ∈ excludedWords, w.map Crossing.index = indexOrder := by
    intro w present
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp present
    exact word_indices n
  have kept := mem_packedUnitAtTwoFor_of_unitAtTwo form (List.mem_map_of_mem (f := word) member)
    (unitAtTwo_of_unit m unit)
  rw [excluded_checked] at kept
  exact List.not_mem_nil kept

/-- Set the bit corresponding to each mask that belongs to a checked orbit. -/
private def mark (bits : Nat) (m : Masks) : Nat := bits ||| 2^(code m)

private theorem testBit_markAll (m : Masks) (masks : List Masks) (bits : Nat) :
    (masks.foldl mark bits).testBit (code m) = true ↔ bits.testBit (code m) = true ∨ m ∈ masks := by
  induction masks generalizing bits with
  | nil => simp
  | cons n rest ih =>
    have same : code n = code m ↔ m = n := ⟨fun h => (code_injective h).symm, fun h => h ▸ rfl⟩
    rw [List.foldl_cons, ih, mark, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, same, List.mem_cons, or_assoc]

private def coveredMasks : List Masks := (replayedMasks ++ excludedMasks).flatMap orbit

set_option maxHeartbeats 6000000 in
private theorem coverage_checked : coveredMasks.foldl mark 0 = 2^4096-1 := by
  decide +kernel

set_option exponentiation.threshold 4096 in
private theorem covered (m : Masks) : m ∈ coveredMasks := by
  have set : (coveredMasks.foldl mark 0).testBit (code m) = true := by
    rw [coverage_checked, Nat.testBit_two_pow_sub_one, decide_eq_true (code_lt m)]
  simpa only [testBit_markAll, Nat.zero_testBit, Bool.false_eq_true, false_or] using set

/-- The unit Jones signings are exactly the orbits of the checked unknot replays. -/
theorem unit_iff_replayed_orbit (m : Masks) : jonesCoefficient (braid m) = oneCoefficient ↔
    ∃ n ∈ replayedMasks, m ∈ orbit n := by
  constructor
  · intro unit
    obtain ⟨n, member, symmetry⟩ := List.mem_flatMap.mp (covered m)
    rcases List.mem_append.mp member with replayed | excluded
    · exact ⟨n,replayed,symmetry⟩
    · exact (not_unit_of_excluded excluded ((invariants_of_orbit symmetry).1.symm.trans unit)).elim
  · rintro ⟨n,replayed,symmetry⟩
    exact (invariants_of_orbit symmetry).1.trans
      (jonesCoefficient_eq_one_of_isUnknot (isUnknot_of_replayed replayed))

/-- The unit-Jones class contains 288 distinct sign triples. -/
theorem count_unit_signings : (replayedMasks.flatMap orbit).eraseDups.length = 288 := by
  decide +kernel

/-- The Jones polynomial detects the unknot for all 4,096 opposite six-pass signings. -/
theorem detects (m : Masks) (unit : jonesCoefficient (braid m) = oneCoefficient) : IsUnknot (braid m) := by
  obtain ⟨n,replayed,symmetry⟩ := (unit_iff_replayed_orbit m).mp unit
  exact (invariants_of_orbit symmetry).2.mpr (isUnknot_of_replayed replayed)

end Jones.FiveStrandSixPass
