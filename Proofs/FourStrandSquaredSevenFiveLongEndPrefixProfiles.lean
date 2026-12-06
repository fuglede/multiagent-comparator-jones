import Proofs.FourStrandSquaredSevenFiveLong

namespace Jones.TL₄.FoldKernelTransfer

/-- Cap-three profiles with single squares in positions zero and five
that pass both packed bands. -/
def sevenFiveLongEndPrefixProfiles : List (List Int) :=
  [[-1,-3,-3,-3,3,-1,-3],
   [-1,-3,-3,3,3,-1,-3],
   [-1,-3,3,-3,3,-1,-3],
   [-1,-3,3,3,3,-1,-3],
   [-1,3,-3,-3,-3,-1,3],
   [-1,3,-3,3,-3,-1,3],
   [-1,3,3,-3,-3,-1,3],
   [-1,3,3,3,-3,-1,3],
   [1,-3,-3,-3,3,1,-3],
   [1,-3,-3,3,3,1,-3],
   [1,-3,3,-3,3,1,-3],
   [1,-3,3,3,3,1,-3],
   [1,3,-3,-3,-3,1,3],
   [1,3,-3,3,-3,1,3],
   [1,3,3,-3,-3,1,3],
   [1,3,3,3,-3,1,3]]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
theorem sevenFiveLongPairSurvivors_zero_five :
    sevenFiveLongPairSurvivors 0 5 = sevenFiveLongEndPrefixProfiles := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
