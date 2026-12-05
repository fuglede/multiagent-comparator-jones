import Proofs.SmoothingBlockCheck
import Proofs.SmoothingBlockEmbedding

/-! Distant crossings have the same smoothing diagram in either order. -/

namespace Jones.DistantSmoothing

open SmoothingBlockReduction

private def leftSmall (a b : Routing) : Rows 3 := [(0,a),(2,b)]
private def rightSmall (a b : Routing) : Rows 3 := [(2,b),(0,a)]

private theorem checkLeft (a b : Routing) : check (leftSmall a b) (boundaryDiagram (leftSmall a b)) 0 = true := by
  cases a <;> cases b <;> decide +kernel

private theorem checkRight (a b : Routing) : check (rightSmall a b) (boundaryDiagram (leftSmall a b)) 0 = true := by
  cases a <;> cases b <;> decide +kernel

variable {n : Nat} (i j : Fin n) (apart : i.val + 1 < j.val)

private def column (k : Nat) : Nat := if k < 2 then i.val + k else j.val + (k-2)

private def embedding (rows : Rows 3) (indices : ∀ row ∈ rows, row.1 = 0 ∨ row.1 = 2) : Embedding 3 n rows where
  column := column i j
  gap k := if k.val = 0 then i else j
  valid := by intro k hk; have := j.isLt; unfold column; split <;> omega
  injective := by intro x hx y hy same; unfold column at same; split at same <;> split at same <;> omega
  adjacent := by intro p hp; rcases indices p hp with h | h <;> simp [h, column]

/-- The common diagram of the two active pairs and the untouched strands. -/
def diagram (a b : Routing) : List Edge := embedDiagram 3 n (column i j) (boundaryDiagram (leftSmall a b))

noncomputable def leftReduction (a b : Routing) : Reduction [(i,a),(j,b)] (diagram i j a b) 0 :=
  (embedding i j apart (leftSmall a b) (by simp [leftSmall])).reduction
    (reductionOfCheck _ _ _ (checkLeft a b))

noncomputable def rightReduction (a b : Routing) : Reduction [(j,b),(i,a)] (diagram i j a b) 0 :=
  (embedding i j apart (rightSmall a b) (by simp [rightSmall])).reduction
    (reductionOfCheck _ _ _ (checkRight a b))

include apart in
theorem sameCount (a b : Routing) (tail : Rows n) :
    componentCount ([(i,a),(j,b)] ++ tail) = componentCount ([(j,b),(i,a)] ++ tail) :=
  ((leftReduction i j apart a b).componentCount_eq tail).trans ((rightReduction i j apart a b).componentCount_eq tail).symm

end Jones.DistantSmoothing
