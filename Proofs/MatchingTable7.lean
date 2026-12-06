import Proofs.MatchingTable7Rows0
import Proofs.MatchingTable7Rows1
import Proofs.MatchingTable7Rows2
import Proofs.MatchingTable7Rows3
import Proofs.MatchingTable7Rows4

/-! The seven-strand boundary matching transfer checked in five row batches. -/

namespace Jones.BoundaryMatchingTransfer.Strands7

private theorem identityChecked : table.checkIdentity 6 428 = true := by decide +kernel

private theorem rowsChecked (m : Fin 429) : table.checkRow 6 m = true := by
  have row {start count : Nat}
      (checked : ((List.range' start count).all (fun i => table.checkRow 6 (Fin.ofNat 429 i))) = true)
      (within : start ≤ m.val ∧ m.val < start+count) : table.checkRow 6 m = true := by
    have bound := List.mem_range'_1.mpr within
    have checked := List.all_eq_true.mp checked m.val bound
    have index : Fin.ofNat 429 m.val = m := Fin.ext (Nat.mod_eq_of_lt m.isLt)
    simpa only [index] using checked
  have upper := m.isLt
  by_cases bound0 : m.val < 86
  · exact row checkedRows0 (by omega)
  by_cases bound1 : m.val < 172
  · exact row checkedRows1 (by omega)
  by_cases bound2 : m.val < 258
  · exact row checkedRows2 (by omega)
  by_cases bound3 : m.val < 344
  · exact row checkedRows3 (by omega)
  exact row checkedRows4 (by omega)

/-- The verified seven-strand smoothing transfer. -/
def model : Model 6 (Fin 429) := table.toModel 6 428 identityChecked rowsChecked

theorem closes_le (m : Fin 429) : model.closes m ≤ 7 :=
  table.toModel_closes_le 6 428 identityChecked rowsChecked m

set_option maxRecDepth 8192 in
theorem closes_positive (m : Fin 429) : 0 < model.closes m :=
  table.toModel_closes_positive 6 428 identityChecked rowsChecked (by decide +kernel) (by decide +kernel) m

theorem vertical (m : Fin 429) (i : Fin 6) : model.appendSmoothing m (i,false) = (0,m) :=
  table.toModel_vertical 6 428 identityChecked rowsChecked m i

theorem loops_le_one (m : Fin 429) (i : Fin 6) : ((model.appendSmoothing m (i,true)).1 ≤ 1) :=
  table.toModel_loops_le_one 6 428 identityChecked rowsChecked m i

set_option maxRecDepth 8192 in
private theorem capLoopsChecked : table.checkFixedCapLoops = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem capLoop_fixed (m : Fin 429) (i : Fin 6)
    (loops : (model.appendSmoothing m (i,true)).1 ≠ 0) :
    (model.appendSmoothing m (i,true)).2 = m :=
  table.toModel_fixedCapLoops 6 428 identityChecked rowsChecked (by decide +kernel) capLoopsChecked m i loops

end Jones.BoundaryMatchingTransfer.Strands7
