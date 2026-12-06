import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order1Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order2Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order3Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order4Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order5Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order6Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order7Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order8Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order10Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order11Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order14Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order16Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order17Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order18Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order19Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order20Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order23Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order24Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order25Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order26Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order27Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order28Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order29Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order30Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order31Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order32Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order33Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order34Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order35Data
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay8
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay1
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay24
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay14
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay29
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay13
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay33
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay43
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay46
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.DualReplay53

/-! Checked shortenings for individual signings of the seven-strand frontier. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def additionalReplays : List SevenShortening :=
  Order0.replays ++ Order1.replays ++ Order2.replays ++ Order3.replays ++ Order4.replays ++
  Order5.replays ++ Order6.replays ++ Order7.replays ++ Order8.replays ++ Order9.replays ++
  Order10.replays ++ Order11.replays ++ Order12.replays ++ Order13.replays ++ Order14.replays ++
  Order15.replays ++ Order16.replays ++ Order17.replays ++ Order18.replays ++ Order19.replays ++
  Order20.replays ++ Order21.replays ++ Order22.replays ++ Order23.replays ++ Order24.replays ++
  Order25.replays ++ Order26.replays ++ Order27.replays ++ Order28.replays ++ Order29.replays ++
  Order30.replays ++ Order31.replays ++ Order32.replays ++ Order33.replays ++ Order34.replays ++
  Order35.replays ++ [dualReplay0, dualReplay8, dualReplay1, dualReplay24, dualReplay14,
  dualReplay29, dualReplay13, dualReplay33, dualReplay43, dualReplay46, dualReplay53]

private theorem additionalReplays_checked : additionalReplays.all SevenShortening.check = true := by
  simp only [additionalReplays, List.all_append, List.all_cons, List.all_nil,
    Order0.checkedReplays, Order1.checkedReplays, Order2.checkedReplays, Order3.checkedReplays,
    Order4.checkedReplays, Order5.checkedReplays, Order6.checkedReplays, Order7.checkedReplays,
    Order8.checkedReplays, Order9.checkedReplays, Order10.checkedReplays, Order11.checkedReplays,
    Order12.checkedReplays, Order13.checkedReplays, Order14.checkedReplays, Order15.checkedReplays,
    Order16.checkedReplays, Order17.checkedReplays, Order18.checkedReplays, Order19.checkedReplays,
    Order20.checkedReplays, Order21.checkedReplays, Order22.checkedReplays, Order23.checkedReplays,
    Order24.checkedReplays, Order25.checkedReplays, Order26.checkedReplays, Order27.checkedReplays,
    Order28.checkedReplays, Order29.checkedReplays, Order30.checkedReplays, Order31.checkedReplays,
    Order32.checkedReplays, Order33.checkedReplays, Order34.checkedReplays, Order35.checkedReplays,
    dualReplay0_checked, dualReplay8_checked, dualReplay1_checked, dualReplay24_checked,
    dualReplay14_checked, dualReplay29_checked, dualReplay13_checked, dualReplay33_checked,
    dualReplay43_checked, dualReplay46_checked, dualReplay53_checked]
  rfl

def certifiedSignings : List Braid := additionalReplays.map fun entry => ⟨6,entry.source⟩

theorem detects (b : Braid) (listed : b ∈ certifiedSignings)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp listed
  exact entry.sound (List.all_eq_true.mp additionalReplays_checked _ member) knot unit

end Jones.FourteenCrossing.SevenFrontier
