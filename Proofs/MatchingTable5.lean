import Proofs.PackedMatchingTable

/-!
# Verified boundary matching table on 5 strands
-/

namespace Jones.BoundaryMatchingTransfer.Strands5

private def table : MatchingTable :=
  #[
    ⟨[5, 6, 7, 8, 9, 0, 1, 2, 3, 4], #[(false, 1), (false, 2), (false, 3), (false, 4)], 5⟩,
    ⟨[1, 0, 7, 8, 9, 6, 5, 2, 3, 4], #[(true, 1), (false, 5), (false, 6), (false, 7)], 4⟩,
    ⟨[5, 2, 1, 8, 9, 0, 7, 6, 3, 4], #[(false, 8), (true, 2), (false, 9), (false, 10)], 4⟩,
    ⟨[5, 6, 3, 2, 9, 0, 1, 8, 7, 4], #[(false, 6), (false, 11), (true, 3), (false, 12)], 4⟩,
    ⟨[5, 6, 7, 4, 3, 0, 1, 2, 9, 8], #[(false, 7), (false, 10), (false, 13), (true, 4)], 4⟩,
    ⟨[1, 0, 5, 8, 9, 2, 7, 6, 3, 4], #[(false, 1), (true, 5), (false, 14), (false, 15)], 3⟩,
    ⟨[1, 0, 3, 2, 9, 6, 5, 8, 7, 4], #[(true, 6), (false, 16), (true, 6), (false, 17)], 3⟩,
    ⟨[1, 0, 7, 4, 3, 6, 5, 2, 9, 8], #[(true, 7), (false, 15), (false, 18), (true, 7)], 3⟩,
    ⟨[7, 2, 1, 8, 9, 6, 5, 0, 3, 4], #[(true, 8), (false, 2), (false, 19), (false, 20)], 3⟩,
    ⟨[5, 2, 1, 6, 9, 0, 3, 8, 7, 4], #[(false, 19), (false, 2), (true, 9), (false, 21)], 3⟩,
    ⟨[5, 2, 1, 4, 3, 0, 7, 6, 9, 8], #[(false, 20), (true, 10), (false, 22), (true, 10)], 3⟩,
    ⟨[5, 8, 3, 2, 9, 0, 7, 6, 1, 4], #[(false, 23), (true, 11), (false, 3), (false, 24)], 3⟩,
    ⟨[5, 6, 3, 2, 7, 0, 1, 4, 9, 8], #[(false, 17), (false, 24), (false, 3), (true, 12)], 3⟩,
    ⟨[5, 6, 9, 4, 3, 0, 1, 8, 7, 2], #[(false, 18), (false, 25), (true, 13), (false, 4)], 3⟩,
    ⟨[1, 0, 5, 6, 9, 2, 3, 8, 7, 4], #[(false, 6), (false, 5), (true, 14), (false, 26)], 2⟩,
    ⟨[1, 0, 5, 4, 3, 2, 7, 6, 9, 8], #[(false, 7), (true, 15), (false, 27), (true, 15)], 2⟩,
    ⟨[1, 0, 3, 2, 9, 8, 7, 6, 5, 4], #[(false, 6), (true, 16), (false, 6), (false, 28)], 2⟩,
    ⟨[1, 0, 3, 2, 7, 6, 5, 4, 9, 8], #[(true, 17), (false, 28), (false, 6), (true, 17)], 2⟩,
    ⟨[1, 0, 9, 4, 3, 6, 5, 8, 7, 2], #[(true, 18), (false, 29), (true, 18), (false, 7)], 2⟩,
    ⟨[3, 2, 1, 0, 9, 6, 5, 8, 7, 4], #[(true, 19), (false, 30), (true, 19), (false, 31)], 2⟩,
    ⟨[7, 2, 1, 4, 3, 6, 5, 0, 9, 8], #[(true, 20), (false, 10), (false, 32), (true, 20)], 2⟩,
    ⟨[5, 2, 1, 6, 7, 0, 3, 4, 9, 8], #[(false, 31), (false, 10), (false, 9), (true, 21)], 2⟩,
    ⟨[5, 2, 1, 4, 3, 0, 9, 8, 7, 6], #[(false, 32), (false, 10), (true, 22), (false, 10)], 2⟩,
    ⟨[7, 8, 3, 2, 9, 6, 5, 0, 1, 4], #[(true, 23), (false, 11), (false, 6), (false, 33)], 2⟩,
    ⟨[5, 4, 3, 2, 1, 0, 7, 6, 9, 8], #[(false, 33), (true, 24), (false, 34), (true, 24)], 2⟩,
    ⟨[5, 8, 9, 4, 3, 0, 7, 6, 1, 2], #[(false, 35), (true, 25), (false, 13), (false, 10)], 2⟩,
    ⟨[1, 0, 5, 6, 7, 2, 3, 4, 9, 8], #[(false, 17), (false, 15), (false, 14), (true, 26)], 1⟩,
    ⟨[1, 0, 5, 4, 3, 2, 9, 8, 7, 6], #[(false, 18), (false, 15), (true, 27), (false, 15)], 1⟩,
    ⟨[1, 0, 3, 2, 5, 4, 7, 6, 9, 8], #[(false, 17), (true, 28), (false, 36), (true, 28)], 1⟩,
    ⟨[1, 0, 9, 4, 3, 8, 7, 6, 5, 2], #[(false, 18), (true, 29), (false, 18), (false, 15)], 1⟩,
    ⟨[3, 2, 1, 0, 9, 8, 7, 6, 5, 4], #[(false, 19), (true, 30), (false, 19), (false, 37)], 3⟩,
    ⟨[3, 2, 1, 0, 7, 6, 5, 4, 9, 8], #[(true, 31), (false, 37), (false, 19), (true, 31)], 1⟩,
    ⟨[9, 2, 1, 4, 3, 6, 5, 8, 7, 0], #[(true, 32), (false, 38), (true, 32), (false, 20)], 1⟩,
    ⟨[7, 4, 3, 2, 1, 6, 5, 0, 9, 8], #[(true, 33), (false, 24), (false, 39), (true, 33)], 1⟩,
    ⟨[5, 4, 3, 2, 1, 0, 9, 8, 7, 6], #[(false, 39), (false, 24), (true, 34), (false, 24)], 3⟩,
    ⟨[7, 8, 9, 4, 3, 6, 5, 0, 1, 2], #[(true, 35), (false, 25), (false, 18), (false, 20)], 1⟩,
    ⟨[1, 0, 3, 2, 5, 4, 9, 8, 7, 6], #[(false, 6), (false, 28), (true, 36), (false, 28)], 2⟩,
    ⟨[3, 2, 1, 0, 5, 4, 7, 6, 9, 8], #[(false, 31), (true, 37), (false, 40), (true, 37)], 2⟩,
    ⟨[9, 2, 1, 4, 3, 8, 7, 6, 5, 0], #[(false, 32), (true, 38), (false, 32), (false, 10)], 2⟩,
    ⟨[9, 4, 3, 2, 1, 6, 5, 8, 7, 0], #[(true, 39), (false, 41), (true, 39), (false, 33)], 2⟩,
    ⟨[3, 2, 1, 0, 5, 4, 9, 8, 7, 6], #[(false, 19), (false, 37), (true, 40), (false, 37)], 1⟩,
    ⟨[9, 4, 3, 2, 1, 8, 7, 6, 5, 0], #[(false, 39), (true, 41), (false, 39), (false, 24)], 1⟩
  ]

private theorem identityChecked : table.checkIdentity 4 41 = true := by decide +kernel

private theorem rowsChecked (m : Fin (41+1)) : table.checkRow 4 m = true := by
  have checked : ((List.finRange (41+1)).all (table.checkRow 4)) = true := by decide +kernel
  exact List.all_eq_true.mp checked m (List.mem_finRange m)

/-- The verified 5-strand smoothing transfer. -/
def model : Model 4 (Fin (41+1)) := table.toModel 4 41 identityChecked rowsChecked

theorem closes_le (m : Fin (41+1)) : model.closes m ≤ 5 :=
  table.toModel_closes_le 4 41 identityChecked rowsChecked m

theorem closes_positive (m : Fin 42) : 0 < model.closes m :=
  table.toModel_closes_positive 4 41 identityChecked rowsChecked (by decide +kernel) (by decide +kernel) m

theorem vertical (m : Fin (41+1)) (i : Fin 4) : model.appendSmoothing m (i, false) = (0, m) :=
  table.toModel_vertical 4 41 identityChecked rowsChecked m i

theorem loops_le_one (m : Fin (41+1)) (i : Fin 4) :
    (model.appendSmoothing m (i, true)).1 ≤ 1 :=
  table.toModel_loops_le_one 4 41 identityChecked rowsChecked m i

theorem capLoop_fixed (m : Fin 42) (i : Fin 4)
    (loops : (model.appendSmoothing m (i,true)).1 ≠ 0) :
    (model.appendSmoothing m (i,true)).2 = m :=
  table.toModel_fixedCapLoops 4 41 identityChecked rowsChecked (by decide +kernel) (by decide +kernel) m i loops


-- Each cap digit has one loop bit and six bits for the target state.
private def packedTable : PackedMatchingTable where
  capWidth := 7
  closureWidth := 3
  caps := 0x613a9ce9546526853e94f29026c097425be7125c0c5091947611584e873984351066417e9a53f9499ea63c91da47321ca23cdcf246a70f2228699c663118c28430b2f28b4a405648a3e5300a297c9de271c95d254631c23703108c3ed8f8e687450c106d92432198226018bae2ab0aa8544c22650982111e90f0f443500d3c705821268a0e301cb0c28482901c305031018202
  closures := 0x94922c92c925249249249b6db6dc925

private theorem checkedPackedTable : packedTable.check 4 table = true := by decide +kernel

/-- The matching model with binary-digit lookup for transitions and closure counts. -/
def packedModel : Model 4 (Fin 42) :=
  packedTable.toModel 4 41 table identityChecked rowsChecked (by decide +kernel) checkedPackedTable

theorem packedModel_eq : packedModel = model :=
  packedTable.toModel_eq 4 41 table identityChecked rowsChecked (by decide +kernel) checkedPackedTable

end Jones.BoundaryMatchingTransfer.Strands5
