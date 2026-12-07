import Init.Data.List.Lemmas
import Init.Data.List.Perm

/-! A structurally recursive merge sort for kernel-checked comparisons.
Only permutation preservation is needed, even if the fuel runs out. -/

namespace Jones.BoundedMergeSort

private def merge (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | fuel+1, x::xs, y::ys =>
    if le x y then x :: merge le fuel xs (y::ys) else y :: merge le fuel (x::xs) ys

private theorem merge_perm (le : α → α → Bool) (fuel : Nat) (xs ys : List α) :
    (merge le fuel xs ys).Perm (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        rw [merge]
        split
        · exact (ih xs (y :: ys)).cons x
        · exact ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm

def sort (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | fuel+1, x::y::xs =>
    let rows := x::y::xs
    let cut := rows.length/2
    merge le rows.length (sort le fuel (rows.take cut)) (sort le fuel (rows.drop cut))

theorem sort_perm (le : α → α → Bool) (fuel : Nat) (xs : List α) : (sort le fuel xs).Perm xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons x tail =>
      cases tail with
      | nil => rfl
      | cons y xs =>
        rw [sort]
        apply (merge_perm ..).trans
        exact ((ih _).append (ih _)).trans (by rw [List.take_append_drop])

theorem perm_of_eq (le : α → α → Bool) (fuel : Nat) (a b : List α)
    (h : sort le fuel a = sort le fuel b) : a.Perm b := by
  have right := sort_perm le fuel b
  rw [← h] at right
  exact (sort_perm le fuel a).symm.trans right

end Jones.BoundedMergeSort
