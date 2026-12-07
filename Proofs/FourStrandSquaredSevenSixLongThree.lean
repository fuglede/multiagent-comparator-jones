import Proofs.FourStrandSquaredSevenSixLong

namespace Jones.TL₄.FoldKernelTransfer

/-- All signed capped shapes with their single square at position 3. -/
theorem sevenSixLongBandBatch_three (sign : Sign) :
    sevenSixLongBandBatch 3 sign = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
