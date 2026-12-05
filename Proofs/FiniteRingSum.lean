import Init.Grind

/-! Finite sums with respect to the commutative ring structure used by `grind`. -/

namespace Jones.FiniteRingSum

open Lean.Grind

def sumOver [CommRing K] (xs : List ι) (f : ι → K) : K :=
  xs.foldr (fun i s => f i+s) 0

theorem sumOver_add [CommRing K] (xs : List ι) (f g : ι → K) :
    sumOver xs (fun i => f i+g i) = sumOver xs f+sumOver xs g := by
  induction xs with
  | nil => simp [sumOver, Semiring.add_zero]
  | cons i xs ih =>
    change f i+g i+sumOver xs (fun i => f i+g i) =
      f i+sumOver xs f+(g i+sumOver xs g)
    rw [ih]
    grind

theorem sumOver_zero [CommRing K] (xs : List ι) :
    sumOver xs (fun _ => (0 : K)) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change 0+sumOver xs (fun _ => (0 : K)) = 0
    rw [ih, Semiring.add_zero]

theorem sumOver_mul [CommRing K] (xs : List ι) (f : ι → K) (c : K) :
    sumOver xs (fun i => f i*c) = sumOver xs f*c := by
  induction xs with
  | nil => simp [sumOver, Semiring.zero_mul]
  | cons i xs ih =>
    change f i*c+sumOver xs (fun i => f i*c) = (f i+sumOver xs f)*c
    rw [ih, Semiring.right_distrib]

theorem sumOver_swap [CommRing K] (xs : List ι) (ys : List κ) (f : ι → κ → K) :
    sumOver xs (fun i => sumOver ys (f i)) = sumOver ys (fun j => sumOver xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0 = sumOver ys (fun _ => (0 : K))
    rw [sumOver_zero]
  | cons i xs ih =>
    change sumOver ys (f i) + sumOver xs (fun k => sumOver ys (f k)) =
      sumOver ys (fun j => f i j + sumOver xs (fun k => f k j))
    rw [sumOver_add, ih]

theorem sumOver_single [CommRing K] [DecidableEq ι] (f : ι → K) (i : ι)
    (indices : List ι) (distinct : indices.Nodup) :
    sumOver indices (fun j => if j = i then f j else 0) = if i ∈ indices then f i else 0 := by
  induction indices with
  | nil => simp [sumOver]
  | cons j indices ih =>
    rw [List.nodup_cons] at distinct
    change (if j = i then f j else 0) + sumOver indices (fun j => if j = i then f j else 0) = _
    rw [ih distinct.2]
    by_cases h : j = i
    · subst j
      simp [distinct.1, Semiring.add_zero]
    · simp [h, Ne.symm h, Semiring.add_comm (0 : K), Semiring.add_zero]

end Jones.FiniteRingSum
