import Proofs.FourStrandSquaredSevenSixLong

namespace Jones.TL₄.FoldKernelTransfer

/-- All signed capped shapes with their single square at position 0. -/
theorem sevenSixLongBandBatch_zero (sign : Sign) :
    sevenSixLongBandBatch 0 sign = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
