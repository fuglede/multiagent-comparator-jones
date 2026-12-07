import Proofs.SignedArtinMoves
import Proofs.FourStrandSmoothing

/-! The two outer generators of a four-strand braid can be ordered within
each block between successive middle generators. -/

namespace Jones.FourStrandBlockOrder

open SignedArtin

/-- No third-generator crossing is immediately followed by a first-generator crossing. -/
def ordered : List (Fin 3) → Bool
  | i :: j :: tail => !(i == 2 && j == 0) && ordered (j :: tail)
  | _ => true

private def insertOuter (c : Crossing 3) : BraidWord 3 → BraidWord 3
  | [] => [c]
  | d :: tail =>
    if d.index = 0 then d :: insertOuter c tail else c :: d :: tail

/-- Move first-generator crossings to the front of each outer block.
The order of occurrences at each generator is preserved. -/
def normalize : BraidWord 3 → BraidWord 3
  | [] => []
  | c :: tail =>
    if c.index = 2 then insertOuter c (normalize tail) else c :: normalize tail

private theorem insertOuter_equiv (c : Crossing 3) (right : c.index = 2) (w : BraidWord 3) :
    Equivalent (c :: w) (insertOuter c w) := by
  induction w with
  | nil => exact .refl _
  | cons d w ih =>
    by_cases left : d.index = 0
    · have far : c.index.val+1 < d.index.val ∨ d.index.val+1 < c.index.val := by rw [left,right]; decide
      have move : Equivalent (c :: d :: w) (d :: c :: w) := by
        cases c
        cases d
        exact (commute_signed _ _ _ _ far).context [] w
      rw [insertOuter,ite_eq_left left]
      exact move.trans (by simpa using ih.context [d] [])
    · simpa [insertOuter,left] using (Equivalent.refl (c :: d :: w))

theorem normalize_equiv (w : BraidWord 3) : Equivalent w (normalize w) := by
  induction w with
  | nil => exact .refl _
  | cons c w ih =>
    have step : Equivalent (c :: w) (c :: normalize w) := by simpa using ih.context [c] []
    by_cases right : c.index = 2
    · simpa [normalize,right] using step.trans (insertOuter_equiv c right (normalize w))
    · simpa [normalize,right] using step

private theorem insertOuter_perm (c : Crossing 3) (w : BraidWord 3) :
    (insertOuter c w).Perm (c :: w) := by
  induction w with
  | nil => exact .refl _
  | cons d w ih =>
    by_cases left : d.index = 0
    · simpa [insertOuter,left] using (ih.cons d).trans (List.Perm.swap c d w)
    · simp [insertOuter,left]

theorem normalize_perm (w : BraidWord 3) : (normalize w).Perm w := by
  induction w with
  | nil => exact .refl _
  | cons c w ih =>
    by_cases right : c.index = 2
    · simpa [normalize,right] using (insertOuter_perm c (normalize w)).trans (ih.cons c)
    · simpa [normalize,right] using ih.cons c

private theorem ordered_tail (i : Fin 3) (w : List (Fin 3)) (h : ordered (i :: w) = true) :
    ordered w = true := by
  cases w with
  | nil => rfl
  | cons j w =>
    simp only [ordered,Bool.and_eq_true] at h
    exact h.2

private theorem ordered_cons (i : Fin 3) (w : List (Fin 3)) (notLast : i ≠ 2)
    (h : ordered w = true) : ordered (i :: w) = true := by
  cases w with
  | nil => rfl
  | cons j w => simp [ordered,notLast,h]

private theorem insertOuter_ordered (c : Crossing 3) (right : c.index = 2) (w : BraidWord 3)
    (h : ordered (w.map Crossing.index) = true) :
    ordered ((insertOuter c w).map Crossing.index) = true := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    by_cases left : d.index = 0
    · simp only [insertOuter,left,ite_true,List.map_cons]
      apply ordered_cons 0 _ (by decide)
      exact ih (ordered_tail d.index _ h)
    · have dn : (d.index == 0) = false := by simpa using left
      simp only [insertOuter,left,ite_false,List.map_cons,ordered,right,dn,Bool.and_false,
        Bool.not_false,Bool.true_and]
      exact h

theorem normalize_ordered (w : BraidWord 3) : ordered ((normalize w).map Crossing.index) = true := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases right : c.index = 2
    · simpa [normalize,right] using insertOuter_ordered c right (normalize w) ih
    · simpa [normalize,right] using ordered_cons c.index _ right ih

theorem normalize_middle_head (c : Crossing 3) (w : BraidWord 3) (middle : c.index = 1) :
    normalize (c :: w) = c :: normalize w := by
  simp [normalize,middle]

private theorem insertOuter_indices_congr {a b : Crossing 3} (index : a.index = b.index)
    {u v : BraidWord 3} (same : u.map Crossing.index = v.map Crossing.index) :
    (insertOuter a u).map Crossing.index = (insertOuter b v).map Crossing.index := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [insertOuter]
  | cons c u ih =>
    cases v with
    | nil => simp at same
    | cons d v =>
      simp only [List.map_cons, List.cons.injEq] at same
      by_cases left : c.index = 0
      · have left' := same.1.symm.trans left
        simp [insertOuter, left, left', ih same.2]
      · have left' : d.index ≠ 0 := fun h => left (same.1.trans h)
        simp [insertOuter, left', index, same.1, same.2]

/-- Ordering the commuting blocks depends only on the generator indices. -/
theorem normalize_indices_congr {u v : BraidWord 3}
    (same : u.map Crossing.index = v.map Crossing.index) :
    (normalize u).map Crossing.index = (normalize v).map Crossing.index := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [normalize]
  | cons c u ih =>
    cases v with
    | nil => simp at same
    | cons d v =>
      simp only [List.map_cons, List.cons.injEq] at same
      by_cases right : c.index = 2
      · have right' := same.1.symm.trans right
        simpa [normalize, right, right'] using insertOuter_indices_congr same.1 (ih same.2)
      · have right' : d.index ≠ 2 := fun h => right (same.1.trans h)
        simp [normalize, right', same.1, ih same.2]

end Jones.FourStrandBlockOrder
