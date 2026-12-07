import Proofs.MatchingTable

/-!
# Verified boundary matching table on 4 strands
-/

namespace Jones.BoundaryMatchingTransfer.Strands4

private def table : MatchingTable :=
  #[
    ⟨[4, 5, 6, 7, 0, 1, 2, 3], #[(false, 1), (false, 2), (false, 3)], 4⟩,
    ⟨[1, 0, 6, 7, 5, 4, 2, 3], #[(true, 1), (false, 4), (false, 5)], 3⟩,
    ⟨[4, 2, 1, 7, 0, 6, 5, 3], #[(false, 6), (true, 2), (false, 7)], 3⟩,
    ⟨[4, 5, 3, 2, 0, 1, 7, 6], #[(false, 5), (false, 8), (true, 3)], 3⟩,
    ⟨[1, 0, 4, 7, 2, 6, 5, 3], #[(false, 1), (true, 4), (false, 9)], 2⟩,
    ⟨[1, 0, 3, 2, 5, 4, 7, 6], #[(true, 5), (false, 10), (true, 5)], 2⟩,
    ⟨[6, 2, 1, 7, 5, 4, 0, 3], #[(true, 6), (false, 2), (false, 11)], 2⟩,
    ⟨[4, 2, 1, 5, 0, 3, 7, 6], #[(false, 11), (false, 2), (true, 7)], 2⟩,
    ⟨[4, 7, 3, 2, 0, 6, 5, 1], #[(false, 12), (true, 8), (false, 3)], 2⟩,
    ⟨[1, 0, 4, 5, 2, 3, 7, 6], #[(false, 5), (false, 4), (true, 9)], 1⟩,
    ⟨[1, 0, 3, 2, 7, 6, 5, 4], #[(false, 5), (true, 10), (false, 5)], 1⟩,
    ⟨[3, 2, 1, 0, 5, 4, 7, 6], #[(true, 11), (false, 13), (true, 11)], 1⟩,
    ⟨[6, 7, 3, 2, 5, 4, 0, 1], #[(true, 12), (false, 8), (false, 5)], 1⟩,
    ⟨[3, 2, 1, 0, 7, 6, 5, 4], #[(false, 11), (true, 13), (false, 11)], 2⟩
  ]

private theorem identityChecked : table.checkIdentity 3 13 = true := by decide +kernel

private theorem rowsChecked (m : Fin (13+1)) : table.checkRow 3 m = true := by
  have checked : ((List.finRange (13+1)).all (table.checkRow 3)) = true := by decide +kernel
  exact List.all_eq_true.mp checked m (List.mem_finRange m)

/-- The verified 4-strand smoothing transfer. -/
def model : Model 3 (Fin (13+1)) := table.toModel 3 13 identityChecked rowsChecked

theorem closes_le (m : Fin (13+1)) : model.closes m ≤ 4 :=
  table.toModel_closes_le 3 13 identityChecked rowsChecked m

theorem vertical (m : Fin (13+1)) (i : Fin 3) : model.appendSmoothing m (i, false) = (0, m) :=
  table.toModel_vertical 3 13 identityChecked rowsChecked m i

theorem loops_le_one (m : Fin (13+1)) (i : Fin 3) :
    (model.appendSmoothing m (i, true)).1 ≤ 1 :=
  table.toModel_loops_le_one 3 13 identityChecked rowsChecked m i

theorem capLoop_fixed (m : Fin 14) (i : Fin 3)
    (loops : (model.appendSmoothing m (i,true)).1 ≠ 0) :
    (model.appendSmoothing m (i,true)).2 = m := by
  let preserves (m : Fin 14) (i : Fin 3) : Bool :=
    decide ((model.appendSmoothing m (i,true)).1 ≠ 0 → (model.appendSmoothing m (i,true)).2 = m)
  have checked : ((List.finRange 14).all fun state => (List.finRange 3).all (preserves state)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked m (List.mem_finRange m))
    i (List.mem_finRange i)) loops

end Jones.BoundaryMatchingTransfer.Strands4
