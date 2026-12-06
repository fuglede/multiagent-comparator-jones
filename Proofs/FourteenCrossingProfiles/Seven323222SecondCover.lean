import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch0
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch2
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch4
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch6
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch8
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch12
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch16
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch20
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch24
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch26
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch28
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondBatch30
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondReplay0
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondReplay7
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondReplay14
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondReplay21
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondReplay28
import Proofs.FourteenCrossingProfiles.Seven323222Checks.SecondReplay35

namespace Jones.FourteenCrossing.Seven323222.Second

open AdjacentProjection

private theorem allBatches : (List.range suffixes.length).all checkBatch = true := by
  rw [suffixes_length]
  have partition : List.range 32 =
      List.range' 0 2 ++
      List.range' 2 2 ++
      List.range' 4 2 ++
      List.range' 6 2 ++
      List.range' 8 4 ++
      List.range' 12 4 ++
      List.range' 16 4 ++
      List.range' 20 4 ++
      List.range' 24 2 ++
      List.range' 26 2 ++
      List.range' 28 2 ++
      List.range' 30 2 := by decide +kernel
  rw [partition]
  simp only [List.all_append, checkBatch0, checkBatch2, checkBatch4, checkBatch6, checkBatch8, checkBatch12, checkBatch16,
    checkBatch20, checkBatch24, checkBatch26, checkBatch28, checkBatch30, Bool.and_self]

private theorem allReplays : (List.range replays.length).all checkReplay = true := by
  rw [replays_length]
  have partition : List.range 42 =
      List.range' 0 7 ++
      List.range' 7 7 ++
      List.range' 14 7 ++
      List.range' 21 7 ++
      List.range' 28 7 ++
      List.range' 35 7 := by decide +kernel
  rw [partition]
  simp only [List.all_append, checkReplay0, checkReplay7, checkReplay14, checkReplay21, checkReplay28, checkReplay35, Bool.and_self]

private theorem validReplays : replays.all SevenShortening.check = true := by
  apply List.all_eq_true.mpr
  intro entry member
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp member
  have within := (List.getElem?_eq_some_iff.mp found).1
  have checked := List.all_eq_true.mp allReplays i (List.mem_range.mpr within)
  simpa only [checkReplay,found,Option.any_some] using checked

theorem detects {hints : List LoweringHint} {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 second hints)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  have batches := allBatches
  rw [checkBatch_eq] at batches
  exact detects_of_sevenExactBatches validReplays suffixes_eq batches eligible knot unit

end Jones.FourteenCrossing.Seven323222.Second
