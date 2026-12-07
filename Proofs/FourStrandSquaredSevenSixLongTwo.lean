import Proofs.FourStrandSquaredSevenSixLong

namespace Jones.TL₄.FoldKernelTransfer

/-- All signed capped shapes with their single square at position 2. -/
theorem sevenSixLongBandBatch_two (sign : Sign) :
    sevenSixLongBandBatch 2 sign = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
