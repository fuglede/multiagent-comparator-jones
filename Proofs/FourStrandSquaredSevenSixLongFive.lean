import Proofs.FourStrandSquaredSevenSixLong

namespace Jones.TL₄.FoldKernelTransfer

/-- All signed capped shapes with their single square at position 5. -/
theorem sevenSixLongBandBatch_five (sign : Sign) :
    sevenSixLongBandBatch 5 sign = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
