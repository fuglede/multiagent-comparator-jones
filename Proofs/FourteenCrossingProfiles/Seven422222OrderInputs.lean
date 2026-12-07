import Proofs.FourteenCrossingProfiles.Seven422222Signings

/-! Partition the signings of one seven-strand order into short kernel checks. -/

namespace Jones.FourteenCrossing.Seven422222Order

open AdjacentProjection BoundaryMatchingTransfer ThirteenCrossing

/-- The order certified in the 4, 2, 2, 2, 2, 2 profile. -/
def order : List Nat := [0,0,0,1,0,5,4,3,2,1,5,4,3,2]

private def signs (mask : Nat) : BraidWord 6 :=
  ((decodeIndices 6 order).zipIdx).map fun (i,j) => ⟨i,if mask.testBit j then .negative else .positive⟩

-- A set bit represents a negative crossing, starting at the first letter.
private def masks : List Nat := [
  1056, 1064, 1072, 1080, 1184, 1192, 1200, 1208, 1312, 1320, 1328, 1336, 1440, 1448, 1456,
  1464, 1568, 1576, 1584, 1592, 1696, 1704, 1712, 1720, 1824, 1832, 1840, 1848, 1952, 1960,
  1968, 1976, 2112, 2120, 2128, 2136, 2240, 2248, 2256, 2264, 2368, 2376, 2384, 2392, 2496,
  2504, 2512, 2520, 2624, 2632, 2640, 2648, 2752, 2760, 2768, 2776, 2880, 2888, 2896, 2904,
  3008, 3016, 3024, 3032, 5152, 5160, 5168, 5176, 5280, 5288, 5296, 5304, 5408, 5416, 5424,
  5432, 5536, 5544, 5552, 5560, 5664, 5672, 5680, 5688, 5792, 5800, 5808, 5816, 5920, 5928,
  5936, 5944, 6048, 6056, 6064, 6072, 6208, 6216, 6224, 6232, 6336, 6344, 6352, 6360, 6464,
  6472, 6480, 6488, 6592, 6600, 6608, 6616, 6720, 6728, 6736, 6744, 6848, 6856, 6864, 6872,
  6976, 6984, 6992, 7000, 7104, 7112, 7120, 7128, 9248, 9256, 9264, 9272, 9376, 9384, 9392,
  9400, 9504, 9512, 9520, 9528, 9632, 9640, 9648, 9656, 9760, 9768, 9776, 9784, 9888, 9896,
  9904, 9912, 10016, 10024, 10032, 10040, 10144, 10152, 10160, 10168, 10304, 10312, 10320,
  10328, 10432, 10440, 10448, 10456, 10560, 10568, 10576, 10584, 10688, 10696, 10704, 10712,
  10816, 10824, 10832, 10840, 10944, 10952, 10960, 10968, 11072, 11080, 11088, 11096, 11200,
  11208, 11216, 11224, 13344, 13352, 13360, 13368, 13472, 13480, 13488, 13496, 13600, 13608,
  13616, 13624, 13728, 13736, 13744, 13752, 13856, 13864, 13872, 13880, 13984, 13992, 14000,
  14008, 14112, 14120, 14128, 14136, 14240, 14248, 14256, 14264, 14400, 14408, 14416, 14424,
  14528, 14536, 14544, 14552, 14656, 14664, 14672, 14680, 14784, 14792, 14800, 14808, 14912,
  14920, 14928, 14936, 15040, 15048, 15056, 15064, 15168, 15176, 15184, 15192, 15296, 15304,
  15312, 15320
]

private def declared : List (BraidWord 6) := masks.map signs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem inputs_eq : signedCandidatesWithSlots 6 order [] = declared := by decide +kernel

def offsets : List Nat := [0,64,128,192]

def batchWords (offset : Nat) : List (BraidWord 6) := (declared.drop offset).take 64

def unchecked (offset : Nat) : List (BraidWord 6) :=
  (batchWords offset).filter fun w => !Seven422222Signings.signings.contains w

def rejects (offset : Nat) : Bool :=
  packedRejectsAllAtTwo Strands7.packedModel (decodeIndices 6 order) (unchecked offset)

set_option maxRecDepth 8192 in
private theorem batches_eq : offsets.flatMap batchWords = declared := by decide +kernel

theorem mem_batch {w : BraidWord 6} (member : w ∈ signedCandidatesWithSlots 6 order []) :
    ∃ offset ∈ offsets, w ∈ batchWords offset := by
  rw [inputs_eq, ← batches_eq] at member
  exact List.mem_flatMap.mp member

theorem unchecked_indices (offset : Nat) (w : BraidWord 6) (member : w ∈ unchecked offset) :
    w.map Crossing.index = decodeIndices 6 order := by
  apply signedCandidatesWithSlots_indices (hints := [])
  rw [inputs_eq]
  exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_filter.mp member).1)

end Jones.FourteenCrossing.Seven422222Order
