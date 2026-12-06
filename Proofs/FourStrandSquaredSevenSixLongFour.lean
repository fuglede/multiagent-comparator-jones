import Proofs.FourStrandSquaredSevenSixLong

namespace Jones.TL₄.FoldKernelTransfer

/-- All signed capped shapes with their single square at position 4. -/
theorem sevenSixLongBandBatch_four (sign : Sign) :
    sevenSixLongBandBatch 4 sign = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
