import Proofs.MatchingTable
import Proofs.PackedMatchingDigits

/-! Kernel-friendly lookup for the computational fields of a checked matching table. -/

namespace Jones.BoundaryMatchingTransfer

/-- Cap transitions and closure counts stored in fixed-width binary digits. A cap
digit stores twice the target state's index plus its loop flag. -/
structure PackedMatchingTable where
  capWidth : Nat
  closureWidth : Nat
  caps : Nat
  closures : Nat

namespace PackedMatchingTable

private def cap (packed : PackedMatchingTable) (n m i : Nat) : Nat :=
  PackedDigits.digit packed.capWidth packed.caps (m*n+i)

private def close (packed : PackedMatchingTable) (m : Nat) : Nat :=
  PackedDigits.digit packed.closureWidth packed.closures m

private def capCode (entry : Bool × Nat) : Nat := 2*entry.2 + entry.1.toNat

/-- Compare the packed data with the original table in one pass over its rows. -/
def check (packed : PackedMatchingTable) (n : Nat) (table : MatchingTable) : Bool :=
  table.toList.zipIdx.all fun (row,m) => packed.close m == row.circles &&
    (List.finRange n).all fun i => packed.cap n m i.val == capCode row.caps[i.val]!

private theorem row_matches (packed : PackedMatchingTable) {n : Nat} {table : MatchingTable}
    (checked : packed.check n table = true) {m : Nat} (valid : m < table.size) :
    packed.close m = table[m]!.circles ∧
      ∀ i : Fin n, packed.cap n m i.val = capCode table[m]!.caps[i.val]! := by
  have listed : (table[m]!,m) ∈ table.toList.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList]
    simp [getElem?_pos, getElem!_pos, valid]
  have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ listed)
  exact ⟨beq_iff_eq.mp row.1, fun i => beq_iff_eq.mp (List.all_eq_true.mp row.2 i (List.mem_finRange i))⟩

private def step (packed : PackedMatchingTable) (m : Fin (k+1)) (s : Smoothing n) : Nat × Fin (k+1) :=
  if s.2 then
    let c := packed.cap n m.val s.1.val
    (c%2,Fin.ofNat (k+1) (c/2))
  else (0,m)

private theorem step_eq (packed : PackedMatchingTable) {n k : Nat} {table : MatchingTable}
    (start : table.checkIdentity n k = true) (rows : ∀ m : Fin (k+1), table.checkRow n m = true)
    (size : table.size = k+1) (checked : packed.check n table = true)
    (m : Fin (k+1)) (s : Smoothing n) :
    packed.step m s = (table.toModel n k start rows).appendSmoothing m s := by
  obtain ⟨i,b⟩ := s
  cases b
  · rfl
  · let entry := table[m.val]!.caps[i.val]!
    have bound : m.val < table.size := by rw [size]; exact m.isLt
    have code := (row_matches packed checked bound).2 i
    change (packed.cap n m.val i.val % 2, Fin.ofNat (k+1) (packed.cap n m.val i.val / 2)) =
      (entry.1.toNat, Fin.ofNat (k+1) entry.2)
    rw [code]
    change ((2*entry.2+entry.1.toNat)%2, Fin.ofNat (k+1) ((2*entry.2+entry.1.toNat)/2)) =
      (entry.1.toNat, Fin.ofNat (k+1) entry.2)
    cases flag : entry.1 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> congr 2 <;> omega

private def replaceLookups (old : Model n M) (transition : M → Smoothing n → Nat × M) (close : M → Nat)
    (sameTransition : ∀ m s, transition m s = old.appendSmoothing m s)
    (sameClose : ∀ m, close m = old.closes m) : Model n M where
  identity := old.identity
  diagram := old.diagram
  appendSmoothing := transition
  closes := close
  empty := by rw [sameClose]; exact old.empty
  firstRow s := by rw [sameTransition]; exact old.firstRow s
  nextRow m s := by rw [sameTransition]; exact old.nextRow m s
  closure m := by rw [sameClose]; exact old.closure m

private theorem replaceLookups_eq (old : Model n M) (transition : M → Smoothing n → Nat × M) (close : M → Nat)
    (sameTransition : ∀ m s, transition m s = old.appendSmoothing m s)
    (sameClose : ∀ m, close m = old.closes m) :
    replaceLookups old transition close sameTransition sameClose = old := by
  obtain rfl : transition = old.appendSmoothing := funext fun m => funext (sameTransition m)
  obtain rfl : close = old.closes := funext sameClose
  cases old
  rfl

/-- Replace the lookup operations of a checked matching model with its packed data. -/
def toModel (packed : PackedMatchingTable) (n k : Nat) (table : MatchingTable)
    (start : table.checkIdentity n k = true) (rows : ∀ m : Fin (k+1), table.checkRow n m = true)
    (size : table.size = k+1) (checked : packed.check n table = true) : Model n (Fin (k+1)) :=
  replaceLookups (table.toModel n k start rows) packed.step (fun m => packed.close m.val)
    (step_eq packed start rows size checked)
    (fun m => (row_matches packed checked (by rw [size]; exact m.isLt)).1)

theorem toModel_eq (packed : PackedMatchingTable) (n k : Nat) (table : MatchingTable)
    (start : table.checkIdentity n k = true) (rows : ∀ m : Fin (k+1), table.checkRow n m = true)
    (size : table.size = k+1) (checked : packed.check n table = true) :
    packed.toModel n k table start rows size checked = table.toModel n k start rows := by
  unfold toModel
  exact replaceLookups_eq _ _ _ _ _

end PackedMatchingTable
end Jones.BoundaryMatchingTransfer
