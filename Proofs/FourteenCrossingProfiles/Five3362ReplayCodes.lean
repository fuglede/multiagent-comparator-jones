import Proofs.FourteenCrossingProfiles.Five3362ReplayCodePiece0
import Proofs.FourteenCrossingProfiles.Five3362ReplayCodePiece210
import Proofs.FourteenCrossingProfiles.Five3362ReplayCodePiece420
import Proofs.FourteenCrossingProfiles.Five3362ReplayCodePiece630

/-! Validity of the indexed shortening codes for the 3, 3, 6, 2 profile. -/

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedCodes : FiveBandCases.checkCodes paths replayCodes = true := by
  have partition : ((((replayCodes.map Prod.snd).flatten.drop 0).take 210) ++
      (((replayCodes.map Prod.snd).flatten.drop 210).take 210) ++
      (((replayCodes.map Prod.snd).flatten.drop 420).take 210) ++
      (((replayCodes.map Prod.snd).flatten.drop 630).take 210)) = (replayCodes.map Prod.snd).flatten := by decide +kernel
  apply List.all_eq_true.mpr
  intro key member
  change key ∈ (replayCodes.map Prod.snd).flatten at member
  apply List.contains_iff_mem.mpr
  change key ∈ FiveBandCases.availableReplayCodes paths
  rw [← partition] at member
  simp only [List.mem_append] at member
  rcases member with ((h0 | h1) | h2) | h3
  · exact codePiece0 key h0
  · exact codePiece210 key h1
  · exact codePiece420 key h2
  · exact codePiece630 key h3

end Jones.FourteenCrossing.Five3362
