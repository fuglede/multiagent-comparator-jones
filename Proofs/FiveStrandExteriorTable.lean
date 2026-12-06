import Proofs.MatchingTable5

/-! Exterior powers of the four-dimensional Burau action model the leading
single-loop matching trace modulo seventeen. The table checks the cup action
and the supertrace on every boundary matching. -/

namespace Jones.BoundaryMatchingTransfer.Strands5.Exterior

abbrev Matrix := Fin 16 → Fin 16 → Int

def identity : Matrix := fun r c => if r = c then 1 else 0

def replaceBit (s : Fin 16) (j i : Nat) : Fin 16 :=
  Fin.ofNat 16 (s.val - 2^j + 2^i)

/-- Right multiplication by four times the induced action of the elementary
Burau transvection difference on exterior powers. -/
def cup (a : Matrix) (i : Fin 4) : Matrix := fun r s =>
  if s.val.testBit i.val then 0
  else (if i.val < 3 && s.val.testBit (i.val+1)
    then 4 * a r (replaceBit s (i.val+1) i.val) else 0) -
    (if 0 < i.val && s.val.testBit (i.val-1)
      then 4 * a r (replaceBit s (i.val-1) i.val) else 0)

def supertrace (a : Matrix) : Int :=
  ((List.finRange 16).map fun i =>
    (if ((List.range 4).countP i.val.testBit) % 2 = 0 then 1 else -1) * a i i).sum

private def stateWords : Array (List (Fin 4)) := #[
  [],
  [0],
  [1],
  [2],
  [3],
  [0,1],
  [0,2],
  [0,3],
  [1,0],
  [1,2],
  [1,3],
  [2,1],
  [2,3],
  [3,2],
  [0,1,2],
  [0,1,3],
  [0,2,1],
  [0,2,3],
  [0,3,2],
  [1,0,2],
  [1,0,3],
  [1,2,3],
  [1,3,2],
  [2,1,0],
  [2,1,3],
  [3,2,1],
  [0,1,2,3],
  [0,1,3,2],
  [0,2,1,3],
  [0,3,2,1],
  [1,0,2,1],
  [1,0,2,3],
  [1,0,3,2],
  [2,1,0,3],
  [2,1,3,2],
  [3,2,1,0],
  [0,2,1,3,2],
  [1,0,2,1,3],
  [1,0,3,2,1],
  [2,1,0,3,2],
  [1,0,2,1,3,2],
  [2,1,0,3,2,1],
]

/-- A representative exterior operator for the verified matching. -/
def stateMatrix (m : Fin 42) : Matrix := (stateWords[m.val]!).foldl
  (fun a i r s => cup a i r s % 17) identity

theorem stateMatrix_identity : stateMatrix model.identity = identity := rfl

theorem stateMatrix_mod (m : Fin 42) (r s : Fin 16) :
    stateMatrix m r s % 17 = stateMatrix m r s := by
  have preserve (w : List (Fin 4)) (a : Matrix)
      (base : ∀ r s, a r s % 17 = a r s) : ∀ r s,
      (w.foldl (fun a i r s => cup a i r s % 17) a) r s % 17 =
        (w.foldl (fun a i r s => cup a i r s % 17) a) r s := by
    induction w generalizing a with
    | nil => exact base
    | cons i w ih =>
      exact ih _ (fun r s => Int.emod_emod _ _)
  apply preserve
  intro r s
  unfold identity
  split <;> decide +kernel

private def targetEntry (m : Fin 42) (i : Fin 4) (r s : Fin 16) : Int :=
  let (loops,target) := model.appendSmoothing m (i,true)
  if loops = 0 then stateMatrix target r s else 0

private def rowCheck (m : Fin 42) : Bool :=
  (supertrace (stateMatrix m) % 17 == if model.closes m = 1 then 1 else 0) &&
    (List.finRange 4).all fun i => (List.finRange 16).all fun r => (List.finRange 16).all fun s =>
      cup (stateMatrix m) i r s % 17 == targetEntry m i r s

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows_checked : (List.finRange 42).all rowCheck = true := by
  decide +kernel

/-- The supertrace detects a single closure loop modulo seventeen. -/
theorem stateMatrix_supertrace (m : Fin 42) :
    supertrace (stateMatrix m) % 17 = if model.closes m = 1 then 1 else 0 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp rows_checked _ (List.mem_finRange m))).1

/-- Multiplication by a cup gives the checked matching successor, with
zero contribution from a closed loop. -/
theorem stateMatrix_append (m : Fin 42) (i : Fin 4) (r s : Fin 16) :
    cup (stateMatrix m) i r s % 17 =
      if (model.appendSmoothing m (i,true)).1 = 0
        then stateMatrix (model.appendSmoothing m (i,true)).2 r s else 0 := by
  have row := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp rows_checked _ (List.mem_finRange m))).2
  have iCheck := List.all_eq_true.mp row _ (List.mem_finRange i)
  have rCheck := List.all_eq_true.mp iCheck _ (List.mem_finRange r)
  exact beq_iff_eq.mp (List.all_eq_true.mp rCheck _ (List.mem_finRange s))

end Jones.BoundaryMatchingTransfer.Strands5.Exterior
