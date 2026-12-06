import Proofs.FourStrandSquaredSevenSixLong

namespace Jones.TL₄.FoldKernelTransfer

/-- All signed capped shapes with their single square at position 1. -/
theorem sevenSixLongBandBatch_one (sign : Sign) :
    sevenSixLongBandBatch 1 sign = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
