import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch0
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch2
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch4
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch6
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch8
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch10
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch11
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch12
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch14
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstBatch15
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstReplay0
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstReplay7
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstReplay9
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstReplay11
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstReplay14
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstReplay21
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstReplay28
import Proofs.FourteenCrossingProfiles.Seven323222Checks.FirstReplay35

namespace Jones.FourteenCrossing.Seven323222.First

open AdjacentProjection

private theorem allBatches : (List.range suffixes.length).all checkBatch = true := by
  rw [suffixes_length]
  have partition : List.range 16 =
      List.range' 0 2 ++
      List.range' 2 2 ++
      List.range' 4 2 ++
      List.range' 6 2 ++
      List.range' 8 2 ++
      List.range' 10 1 ++
      List.range' 11 1 ++
      List.range' 12 2 ++
      List.range' 14 1 ++
      List.range' 15 1 := by decide +kernel
  rw [partition]
  simp only [List.all_append, checkBatch0, checkBatch2, checkBatch4, checkBatch6, checkBatch8, checkBatch10, checkBatch11, checkBatch12, checkBatch14, checkBatch15, Bool.and_self]

private theorem allReplays : (List.range replays.length).all checkReplay = true := by
  rw [replays_length]
  have partition : List.range 42 =
      List.range' 0 7 ++
      List.range' 7 2 ++
      List.range' 9 2 ++
      List.range' 11 3 ++
      List.range' 14 7 ++
      List.range' 21 7 ++
      List.range' 28 7 ++
      List.range' 35 7 := by decide +kernel
  rw [partition]
  simp only [List.all_append, checkReplay0, checkReplay7, checkReplay9, checkReplay11,
    checkReplay14, checkReplay21, checkReplay28, checkReplay35, Bool.and_self]

private theorem validReplays : replays.all SevenShortening.check = true := by
  apply List.all_eq_true.mpr
  intro entry member
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp member
  have within := (List.getElem?_eq_some_iff.mp found).1
  have checked := List.all_eq_true.mp allReplays i (List.mem_range.mpr within)
  simpa only [checkReplay,found,Option.any_some] using checked

theorem detects {hints : List LoweringHint} {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 first hints)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  have batches := allBatches
  rw [checkBatch_eq] at batches
  exact detects_of_sevenExactBatches validReplays suffixes_eq batches eligible knot unit

end Jones.FourteenCrossing.Seven323222.First
