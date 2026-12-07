import Proofs.FourteenCrossingCertifiedCases

/-! The initial five-strand profile list for the fourteen-crossing reduction. -/

namespace Jones.FourteenCrossing

/-- Five-strand profiles left by the checked cyclic and signed covers. -/
def fiveFrontierProfiles : List (List Nat) := [
  [5,5,2,2], [5,4,3,2], [5,4,2,3], [5,3,4,2], [5,3,3,3], [5,2,4,3],
  [4,5,3,2], [4,4,4,2], [4,4,3,3], [4,3,5,2], [4,3,4,3], [4,3,3,4], [4,2,5,3],
  [3,5,4,2], [3,5,3,3], [3,4,5,2], [3,4,4,3], [3,3,5,3], [3,3,4,4], [3,2,5,4],
  [2,5,5,2], [2,5,4,3], [2,4,5,3]
]

theorem fiveFrontierProfiles_eq :
    (TwelveCrossing.multiplicityProfiles 4 6).filter
      (fun p => !(certifiedProfilesAfterCyclicLowering 4).contains p) = fiveFrontierProfiles := by
  calc
    _ = (TwelveCrossing.multiplicityProfiles 4 6).filter (fun p => !fiveProfileCovered p) := by
      apply List.filter_congr
      intro p listed
      apply congrArg Bool.not
      exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (fiveProfileCovered_iff listed).symm)
    _ = fiveFrontierProfiles := by decide +kernel

end Jones.FourteenCrossing
