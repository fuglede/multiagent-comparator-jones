import Proofs.MatchingTable7Data

namespace Jones.BoundaryMatchingTransfer.Strands7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedRows1 : ((List.range' 86 86).all (fun i => table.checkRow 6 (Fin.ofNat 429 i))) = true := by
  decide +kernel

end Jones.BoundaryMatchingTransfer.Strands7
