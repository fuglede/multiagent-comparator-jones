import Proofs.BoundaryMatchingTransfer

/-!
# Certification of finite boundary matching tables

Each row records the partner of every endpoint, one cap transition per
generator, and the number of components upon closure. The checker compares
these data against the defining smoothing graph.
-/

namespace Jones.BoundaryMatchingTransfer

open ComponentFrontier

structure MatchingRow where
  partners : List Nat
  caps : Array (Bool × Nat)
  circles : Nat
  deriving Inhabited

abbrev MatchingTable := Array MatchingRow

namespace MatchingTable

private def diagram (table : MatchingTable) (n : Nat) (m : Fin (k+1)) : Diagram :=
  let endpoint (p : Nat) : Endpoint := if p ≤ n then (false, p) else (true, p - (n+1))
  table[m.val]!.partners.zipIdx.filterMap fun (partner, i) =>
    if i < partner then some [endpoint i, endpoint partner] else none

private def step (table : MatchingTable) (m : Fin (k+1)) (s : Smoothing n) : Nat × Fin (k+1) :=
  if s.2 then
    let (loops, target) := table[m.val]!.caps[s.1.val]!
    (loops.toNat, Fin.ofNat (k+1) target)
  else (0, m)

private def closes (table : MatchingTable) (m : Fin (k+1)) : Nat := table[m.val]!.circles

private def advanceCheck (table : MatchingTable) (r : Nat) (m : Fin (k+1))
    (s : Smoothing n) (start : Components) : Bool :=
  let (loops, target) := table.step m s
  (sortComponents (advance n r s.1 s.routing start)).isPerm
    (sortComponents (boundary (r+1) (table.diagram n target) ++ List.replicate loops []))

private def checkSmoothings (n : Nat) (valid : Smoothing n → Bool) : Bool :=
  (List.finRange n).all fun i => valid (i, false) && valid (i, true)

private theorem checkedSmoothing {valid : Smoothing n → Bool}
    (checked : checkSmoothings n valid = true) (s : Smoothing n) : valid s = true := by
  obtain ⟨i, b⟩ := s
  have mask := List.all_eq_true.mp checked i (List.mem_finRange i)
  cases b
  · exact (Bool.and_eq_true_iff.mp mask).1
  · exact (Bool.and_eq_true_iff.mp mask).2

def checkIdentity (table : MatchingTable) (n k : Nat) : Bool :=
  decide (countFrom n 0 (frontier n 0) [] = table.closes (0 : Fin (k+1))) &&
    checkSmoothings n fun s => table.advanceCheck 0 (0 : Fin (k+1)) s (frontier n 0)

def checkRow (table : MatchingTable) (n : Nat) (m : Fin (k+1)) : Bool :=
  decide (((closeEdges n 1).foldl joinComponents (boundary 1 (table.diagram n m))).length =
    table.closes m) && decide (table.closes m ≤ n + 1) &&
    checkSmoothings n fun s => table.advanceCheck 1 m s (boundary 1 (table.diagram n m))

/-- The locally checked table computes smoothing component counts at every word length. -/
def toModel (table : MatchingTable) (n k : Nat)
    (start : table.checkIdentity n k = true)
    (rows : ∀ m : Fin (k+1), table.checkRow n m = true) : Model n (Fin (k+1)) where
  identity := 0
  diagram := table.diagram n
  appendSmoothing := table.step
  closes := table.closes
  empty := of_decide_eq_true (Bool.and_eq_true_iff.mp start).1
  firstRow s := LayoutEq.of_sorted_perm (List.isPerm_iff.mp
    (checkedSmoothing (Bool.and_eq_true_iff.mp start).2 s))
  nextRow m s := LayoutEq.of_sorted_perm (List.isPerm_iff.mp
    (checkedSmoothing (Bool.and_eq_true_iff.mp (rows m)).2 s))
  closure m := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (rows m)).1).1

theorem toModel_closes_le (table : MatchingTable) (n k : Nat)
    (start : table.checkIdentity n k = true)
    (rows : ∀ m : Fin (k+1), table.checkRow n m = true) (m : Fin (k+1)) :
    (table.toModel n k start rows).closes m ≤ n+1 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (rows m)).1).2

@[simp] theorem toModel_vertical (table : MatchingTable) (n k : Nat)
    (start : table.checkIdentity n k = true)
    (rows : ∀ m : Fin (k+1), table.checkRow n m = true) (m : Fin (k+1)) (i : Fin n) :
    (table.toModel n k start rows).appendSmoothing m (i, false) = (0, m) := rfl

theorem toModel_loops_le_one (table : MatchingTable) (n k : Nat)
    (start : table.checkIdentity n k = true)
    (rows : ∀ m : Fin (k+1), table.checkRow n m = true) (m : Fin (k+1)) (i : Fin n) :
    ((table.toModel n k start rows).appendSmoothing m (i, true)).1 ≤ 1 := by
  change (table[m.val]!.caps[i.val]!).1.toNat ≤ 1
  cases (table[m.val]!.caps[i.val]!).1 <;> decide

end MatchingTable
end Jones.BoundaryMatchingTransfer
