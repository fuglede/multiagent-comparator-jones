import Proofs.TemperleyLiebZeroTensor
import Proofs.FiniteRingSum

/-!
# Fox action on square minors

Laplace expansion on ordered columns gives the exterior coefficients of
a row list. A crossing acts on those coefficients through the occupied
columns of the binary tensor model.
-/

namespace Jones.TemperleyLiebZero.Tensor

open Lean.Grind FiniteRingSum

variable {K : Type} [CommRing K]

abbrev Row (K : Type) := Nat → K

/-- Take the exterior product with a new leading row, using Laplace
expansion on the ordered list of columns. -/
def wedgeRow (r : Row K) (f : List Nat → K) : List Nat → K
  | [] => 0
  | j :: js => r j * f js - wedgeRow r (fun rest => f (j :: rest)) js

private theorem wedgeRow_linear_input (r : Row K) (p q : K) (f g : List Nat → K) (js : List Nat) :
    wedgeRow r (fun rest => p * f rest + q * g rest) js =
      p * wedgeRow r f js + q * wedgeRow r g js := by
  induction js generalizing f g with
  | nil => simp only [wedgeRow, Semiring.mul_zero, Semiring.add_zero]
  | cons j js ih =>
    simp only [wedgeRow, ih]
    grind only

private theorem wedgeRow_zero_input (r : Row K) (cols : List Nat) :
    wedgeRow r (fun _ => 0) cols = 0 := by
  have linear := wedgeRow_linear_input r 0 0 (fun _ => 0) (fun _ => 0) cols
  simpa only [Semiring.zero_mul, Semiring.add_zero] using linear

private theorem wedgeRow_linear_row (x y : Row K) (p q : K) (f : List Nat → K) (js : List Nat) :
    wedgeRow (fun j => p * x j + q * y j) f js =
      p * wedgeRow x f js + q * wedgeRow y f js := by
  induction js generalizing f with
  | nil => simp only [wedgeRow, Semiring.mul_zero, Semiring.add_zero]
  | cons j js ih =>
    simp only [wedgeRow, ih]
    grind only

private theorem wedgeRow_cons_pair (x y : Row K) (f : List Nat → K) (j : Nat) (js : List Nat) :
    wedgeRow x (wedgeRow y f) (j::js) =
      x j * wedgeRow y f js - y j * wedgeRow x f js +
        wedgeRow x (wedgeRow y (fun rest => f (j::rest))) js := by
  change x j * wedgeRow y f js -
    wedgeRow x (fun rest => y j * f rest - wedgeRow y (fun zs => f (j::zs)) rest) js = _
  have linear :
      (fun rest => y j * f rest - wedgeRow y (fun zs => f (j::zs)) rest) =
        fun rest => y j * f rest + (-1) * wedgeRow y (fun zs => f (j::zs)) rest := by
    funext rest
    grind only
  rw [linear, wedgeRow_linear_input]
  grind only

private theorem wedgeRow_repeat (r : Row K) (f : List Nat → K) (js : List Nat) :
    wedgeRow r (wedgeRow r f) js = 0 := by
  induction js generalizing f with
  | nil => rfl
  | cons j js ih =>
    rw [wedgeRow_cons_pair, ih]
    grind only

private theorem wedgeRow_swap (x y : Row K) (f : List Nat → K) (js : List Nat) :
    wedgeRow x (wedgeRow y f) js = -wedgeRow y (wedgeRow x f) js := by
  induction js generalizing f with
  | nil =>
    change (0 : K) = -0
    grind only
  | cons j js ih =>
    rw [wedgeRow_cons_pair, wedgeRow_cons_pair y x, ih]
    grind only

/-- The determinant of the submatrix given by ordered rows and columns.
Lists of different lengths give zero. -/
def minor (rows : List (Row K)) (cols : List Nat) : K :=
  rows.foldr wedgeRow (fun js => if js.isEmpty then 1 else 0) cols

private theorem minor_cons (x : Row K) (xs : List (Row K)) (cols : List Nat) :
    minor (x::xs) cols = wedgeRow x (minor xs) cols := rfl

private theorem minor_linear_front (front : List (Row K)) (p q : K)
    (rows left right : List (Row K))
    (linear : ∀ cols, minor rows cols = p * minor left cols + q * minor right cols)
    (cols : List Nat) :
    minor (front++rows) cols = p * minor (front++left) cols + q * minor (front++right) cols := by
  induction front generalizing cols with
  | nil => exact linear cols
  | cons x front ih =>
    simp only [List.cons_append, minor_cons]
    rw [funext ih, wedgeRow_linear_input]

/-- A selected row transforms linearly in its own position in a minor. -/
theorem minor_linear_row (front back : List (Row K)) (x y : Row K) (p q : K) (cols : List Nat) :
    minor (front ++ (fun j => p * x j + q * y j) :: back) cols =
      p * minor (front ++ x :: back) cols + q * minor (front ++ y :: back) cols := by
  apply minor_linear_front
  intro js
  simp only [minor_cons, wedgeRow_linear_row]

/-- Transforming two consecutive selected rows multiplies their minor by
the determinant of the local two-by-two transformation. -/
theorem minor_linear_pair (front back : List (Row K)) (x y : Row K) (p q r s : K)
    (cols : List Nat) :
    minor (front ++ (fun j => p * x j + q * y j) :: (fun j => r * x j + s * y j) :: back) cols =
      (p*s-q*r) * minor (front ++ x :: y :: back) cols := by
  rw [show (p*s-q*r) * minor (front ++ x :: y :: back) cols =
    (p*s-q*r) * minor (front ++ x :: y :: back) cols + 0 * minor (front ++ y :: x :: back) cols
    by simp only [Semiring.zero_mul, Semiring.add_zero]]
  apply minor_linear_front
  intro js
  change wedgeRow (fun j => p * x j + q * y j)
      (wedgeRow (fun j => r * x j + s * y j) (minor back)) js =
    (p*s-q*r) * wedgeRow x (wedgeRow y (minor back)) js +
      0 * wedgeRow y (wedgeRow x (minor back)) js
  rw [wedgeRow_linear_row, funext (wedgeRow_linear_row x y r s (minor back))]
  simp only [wedgeRow_linear_input, wedgeRow_repeat, wedgeRow_swap y x]
  grind only

private def selectRows (indices : List Nat) (mask : Coloring) (rows : Nat → Row K) : List (Row K) :=
  (indices.filter (fun j => !(mask j))).map rows

omit [CommRing K] in
private theorem selectRows_append (front back : List Nat) (mask : Coloring) (rows : Nat → Row K) :
    selectRows (front++back) mask rows = selectRows front mask rows ++ selectRows back mask rows := by
  simp only [selectRows, List.filter_append, List.map_append]

omit [CommRing K] in
private theorem selectRows_congr (indices : List Nat) (mask other : Coloring) (rows matrix : Nat → Row K)
    (sameMask : ∀ j ∈ indices, mask j = other j) (sameRows : ∀ j ∈ indices, rows j = matrix j) :
    selectRows indices mask rows = selectRows indices other matrix := by
  induction indices with
  | nil => rfl
  | cons j indices ih =>
    have tail := ih (fun k hk => sameMask _ (List.mem_cons_of_mem _ hk))
      (fun k hk => sameRows _ (List.mem_cons_of_mem _ hk))
    unfold selectRows at tail
    have bit := sameMask j List.mem_cons_self
    have row := sameRows j List.mem_cons_self
    change (List.filter (fun k => !mask k) (j::indices)).map rows =
      (List.filter (fun k => !other k) (j::indices)).map matrix
    cases hb : mask j <;> simp only [List.filter_cons, hb, ← bit, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false, List.map_cons, row, tail]

/-- Apply a signed Fox crossing to two consecutive rows of a matrix. -/
def foxRows (sign : Sign) (i : Nat) (rows : Nat → Row K) (j : Nat) : Row K :=
  fun k => foxCrossing sign i (fun r => rows r k) j

private theorem foxRows_fixed (sign : Sign) (i j : Nat) (rows : Nat → Row K)
    (left : j ≠ i) (right : j ≠ i+1) : foxRows sign i rows j = rows j := by
  funext k
  simp only [foxRows, foxCrossing, left, right, or_false, ite_false]

/-- Split the column indices around two adjacent sites. -/
theorem range_split_crossing (cols i : Nat) (bound : i+1 < cols) :
    List.range cols = List.range i ++ [i,i+1] ++ List.range' (i+2) (cols-i-2) := by
  have initial : List.range (i+2) = List.range i ++ [i,i+1] := by
    rw [show i+2 = i+1+1 by omega, List.range_succ, List.range_succ, List.append_assoc]
    rfl
  calc
    _ = List.range (i+2) ++ List.range' (i+2) (cols-i-2) := by
      have join := List.range'_append_1 (s := 0) (m := i+2) (n := cols-i-2)
      simp only [Nat.zero_add, show i+2+(cols-i-2) = cols by omega, ← List.range_eq_range'] at join
      exact join.symm
    _ = _ := by rw [initial]

private theorem localRow_left (sign : Sign) (i : Nat) (rows : Nat → Row K) :
    foxRows sign i rows i =
      fun k => (1 + (if sign = .positive then 1 else -1)) * rows i k +
        (-(if sign = .positive then 1 else -1)) * rows (i+1) k := by
  funext k
  simp only [foxRows, foxCrossing, true_or, ite_true]
  grind only

private theorem localRow_right (sign : Sign) (i : Nat) (rows : Nat → Row K) :
    foxRows sign i rows (i+1) =
      fun k => (if sign = .positive then 1 else -1) * rows i k +
        (1 - (if sign = .positive then 1 else -1)) * rows (i+1) k := by
  funext k
  simp only [foxRows, foxCrossing, or_true, ite_true]
  grind only

/-- Form the minor whose row indices are occupied and whose column list
is fixed. The row width specifies the range the mask can select. -/
def maskedMinor (cols : Nat) (rows : Nat → Row K) (columnIndices : List Nat) (mask : Coloring) : K :=
  minor (selectRows (List.range cols) mask rows) columnIndices

/-- Applying a Fox crossing to a matrix induces the binary tensor
action on every column of its compound matrix, in every degree. -/
theorem maskedMinor_foxRows (cols i : Nat) (bound : i+1 < cols) (sign : Sign)
    (rows : Nat → Row K) (columnIndices : List Nat) (mask : Coloring) :
    maskedMinor cols (foxRows sign i rows) columnIndices mask =
      exteriorFox sign i (maskedMinor cols rows columnIndices) mask := by
  let pre := List.range i
  let post := List.range' (i+2) (cols-i-2)
  let front := selectRows pre mask rows
  let back := selectRows post mask rows
  have preOutside (j : Nat) (mem : j ∈ pre) : j ≠ i ∧ j ≠ i+1 := by
    have lt := List.mem_range.mp mem
    exact ⟨by omega, by omega⟩
  have postOutside (j : Nat) (mem : j ∈ post) : j ≠ i ∧ j ≠ i+1 := by
    have le := (List.mem_range'_1.mp mem).1
    exact ⟨by omega, by omega⟩
  have transformed (indices : List Nat) (apart : ∀ j ∈ indices, j ≠ i ∧ j ≠ i+1) :
      selectRows indices mask (foxRows sign i rows) = selectRows indices mask rows :=
    selectRows_congr _ _ _ _ _ (fun _ _ => rfl)
      (fun j hj => foxRows_fixed sign i j rows (apart j hj).1 (apart j hj).2)
  have swapped (indices : List Nat) (apart : ∀ j ∈ indices, j ≠ i ∧ j ≠ i+1) :
      selectRows indices (swapColor i mask) rows = selectRows indices mask rows :=
    selectRows_congr _ _ _ _ _ (fun j hj => swapColor_fixed i j mask (apart j hj).1 (apart j hj).2)
      (fun _ _ => rfl)
  have splitMask (anyMask : Coloring) (anyRows : Nat → Row K) :
      maskedMinor cols anyRows columnIndices anyMask =
        minor (selectRows pre anyMask anyRows ++
          selectRows [i,i+1] anyMask anyRows ++ selectRows post anyMask anyRows) columnIndices := by
    unfold maskedMinor
    rw [range_split_crossing cols i bound, selectRows_append, selectRows_append]
  rw [exteriorFox, splitMask, transformed pre preOutside, transformed post postOutside,
    splitMask mask rows, splitMask (swapColor i mask) rows, swapped pre preOutside, swapped post postOutside]
  change minor (front ++ selectRows [i,i+1] mask (foxRows sign i rows) ++ back) columnIndices =
    if mask i = mask (i+1) then minor (front ++ selectRows [i,i+1] mask rows ++ back) columnIndices
    else _
  cases left : mask i <;> cases right : mask (i+1) <;>
    simp only [selectRows, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil,
      swapColor_left, swapColor_right, left, right, Bool.not_true, Bool.not_false,
      Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false, List.append_assoc,
      List.nil_append, List.cons_append, localRow_left, localRow_right] <;>
    try rfl
  · rw [minor_linear_pair]
    grind only
  · rw [minor_linear_row]
    dsimp only [front, back, selectRows]
    grind only
  · rw [minor_linear_row]
    dsimp only [front, back, selectRows]
    grind only

/-- The unreduced Fox matrix is obtained by applying the row operations
in the same composition order as the occupation-basis tensor. -/
def foxMatrixFrom (w : BraidWord n) (rows : Nat → Row K) : Nat → Row K :=
  w.foldr (fun c matrix => foxRows c.sign c.index.val matrix) rows

theorem maskedMinor_foxMatrixFrom (w : BraidWord n) (rows : Nat → Row K)
    (columnIndices : List Nat) :
    maskedMinor (n+1) (foxMatrixFrom w rows) columnIndices =
      exteriorFoxWord w (maskedMinor (n+1) rows columnIndices) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    funext mask
    change maskedMinor (n+1) (foxRows c.sign c.index.val (foxMatrixFrom w rows)) columnIndices mask =
      exteriorFox c.sign c.index.val (exteriorFoxWord w (maskedMinor (n+1) rows columnIndices)) mask
    rw [maskedMinor_foxRows _ _ (Nat.succ_lt_succ c.index.isLt), ih]

private theorem wedgeRow_zero_on_columns (r : Row K) (f : List Nat → K) (cols : List Nat)
    (zero : ∀ j ∈ cols, r j = 0) : wedgeRow r f cols = 0 := by
  induction cols generalizing f with
  | nil => rfl
  | cons j cols ih =>
    rw [wedgeRow, zero j List.mem_cons_self, ih _ (fun k hk => zero k (List.mem_cons_of_mem _ hk))]
    grind only

private theorem wedgeRow_zero_at_column (r : Row K) (f : List Nat → K) (cols : List Nat) (j : Nat)
    (zero : r j = 0) (vanishes : ∀ rest, j ∈ rest → f rest = 0) (mem : j ∈ cols) :
    wedgeRow r f cols = 0 := by
  induction cols generalizing f with
  | nil => cases mem
  | cons k cols ih =>
    by_cases same : j = k
    · subst k
      rw [wedgeRow, zero, funext (fun rest => vanishes (j::rest) List.mem_cons_self), wedgeRow_zero_input]
      grind only
    · have tail : j ∈ cols := (List.mem_cons.mp mem).resolve_left same
      rw [wedgeRow, vanishes cols tail,
        ih _ (fun rest restMem => vanishes _ (List.mem_cons_of_mem _ restMem)) tail]
      grind only

private theorem minor_zero_at_column (rows : List (Row K)) (cols : List Nat) (j : Nat)
    (zero : ∀ r ∈ rows, r j = 0) (mem : j ∈ cols) : minor rows cols = 0 := by
  induction rows generalizing cols with
  | nil =>
    cases cols with
    | nil => cases mem
    | cons => rfl
  | cons r rs ih =>
    exact wedgeRow_zero_at_column r (minor rs) cols j (zero r List.mem_cons_self)
      (fun rest h => ih rest (fun u hu => zero u (List.mem_cons_of_mem _ hu)) h) mem

/-- The identity matrix before any Fox crossings. -/
def identityRows (K : Type) [Zero K] [One K] (i j : Nat) : K := if i = j then 1 else 0

private theorem minor_identityRows (rowIndices colIndices : List Nat)
    (sortedRows : rowIndices.Pairwise (· < ·)) (sortedCols : colIndices.Pairwise (· < ·)) :
    minor (rowIndices.map (identityRows K)) colIndices =
      if rowIndices = colIndices then 1 else 0 := by
  induction rowIndices generalizing colIndices with
  | nil =>
    cases colIndices <;> simp [minor]
  | cons i rowIndices ih =>
    cases colIndices with
    | nil => rfl
    | cons j colIndices =>
      obtain ⟨afterI,restRows⟩ := List.pairwise_cons.mp sortedRows
      obtain ⟨afterJ,restCols⟩ := List.pairwise_cons.mp sortedCols
      by_cases same : i = j
      · subst j
        have zero := wedgeRow_zero_on_columns (identityRows K i)
          (fun rest => minor (rowIndices.map (identityRows K)) (i::rest)) colIndices
          (fun k hk => by simp [identityRows, Nat.ne_of_lt (afterJ k hk)])
        simp only [List.map_cons, minor_cons, wedgeRow, identityRows, ite_true, Semiring.one_mul,
          List.cons.injEq, true_and] at ⊢
        rw [zero, ih colIndices restRows restCols]
        grind only
      · have different : i::rowIndices ≠ j::colIndices :=
          fun h => same (List.cons.inj h).1
        rw [ite_eq_right different]
        by_cases earlier : i < j
        · apply wedgeRow_zero_on_columns
          intro k hk
          have later : i < k := by
            rcases List.mem_cons.mp hk with rfl | inTail
            · exact earlier
            · exact Nat.lt_trans earlier (afterJ k inTail)
          simp [identityRows, Nat.ne_of_lt later]
        · apply minor_zero_at_column _ _ j _ List.mem_cons_self
          intro r hr
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
          have before : j < k := by
            rcases List.mem_cons.mp hk with rfl | inTail
            · omega
            · have := afterI k inTail
              omega
          simp [identityRows, Ne.symm (Nat.ne_of_lt before)]

/-- The increasing list of occupied columns in a mask. -/
def occupied (cols : Nat) (s : Coloring) : List Nat := (List.range cols).filter (fun j => !(s j))

private theorem occupied_eq_iff (cols : Nat) (s t : Coloring) :
    occupied cols s = occupied cols t ↔ ∀ j < cols, t j = s j := by
  constructor
  · intro same j bound
    have mem (mask : Coloring) : j ∈ occupied cols mask ↔ mask j = false := by
      simp [occupied, bound]
    have bit : (t j = false) ↔ (s j = false) := by
      rw [← mem, ← mem, same]
    cases hs : s j <;> cases ht : t j <;> simp_all
  · intro same
    unfold occupied
    apply List.filter_congr
    intro j mem
    rw [same j (List.mem_range.mp mem)]

private theorem occupied_sorted (cols : Nat) (s : Coloring) : (occupied cols s).Pairwise (· < ·) :=
  List.pairwise_filter.mpr (List.pairwise_lt_range.imp (fun lt _ _ => lt))

private theorem maskedMinor_identityRows (n : Nat) (s : Coloring) :
    maskedMinor (n+1) (identityRows K) (occupied (n+1) s) = diagonalMask K s n := by
  funext t
  classical
  change minor ((occupied (n+1) t).map (identityRows K)) (occupied (n+1) s) = _
  rw [minor_identityRows _ _ (occupied_sorted _ _) (occupied_sorted _ _), diagonalMask_ite]
  have equivalent : (∀ j < n+1, t j = s j) ↔ ∀ j ≤ n, t j = s j := by
    exact ⟨fun h j hj => h j (by omega), fun h j hj => h j (by omega)⟩
  simp only [eq_comm (a := occupied (n+1) t), occupied_eq_iff, equivalent]

/-- The unreduced Fox matrix of a braid word. -/
def foxMatrix (K : Type) [CommRing K] (w : BraidWord n) : Nat → Row K :=
  foxMatrixFrom w (identityRows K)

/-- A diagonal coefficient of the occupation-basis Fox action is the
principal minor on the occupied columns. -/
theorem exteriorFoxWord_diagonal_eq_minor (w : BraidWord n) (s : Coloring) :
    exteriorFoxWord w (diagonalMask K s n) s =
      maskedMinor (n+1) (foxMatrix K w) (occupied (n+1) s) s := by
  rw [← maskedMinor_identityRows, ← maskedMinor_foxMatrixFrom]
  rfl

/-- The marked trace sums exactly the principal minors containing the
first strand, with the quantum weights on the remaining columns. -/
theorem markedTrace_exteriorFox_eq_principalMinors (a : K) (w : BraidWord n) :
    markedTrace a n (exteriorFoxWord w) = markedSum a n (fun s =>
      maskedMinor (n+1) (foxMatrix K w) (occupied (n+1) s) s) := by
  simp only [markedTrace_eq_markedSum, exteriorFoxWord_diagonal_eq_minor]

private theorem minor_swap_rows (front back : List (Row K)) (x y : Row K) (cols : List Nat) :
    minor (front ++ x :: y :: back) cols = -minor (front ++ y :: x :: back) cols := by
  have localSwap (js : List Nat) : minor (x::y::back) js =
      (-1) * minor (y::x::back) js + 0 * minor back js := by
    change wedgeRow x (wedgeRow y (minor back)) js =
      (-1) * wedgeRow y (wedgeRow x (minor back)) js + 0 * minor back js
    rw [wedgeRow_swap]
    grind only
  have lifted := minor_linear_front front (-1) 0 (x::y::back) (y::x::back) back localSwap cols
  rw [lifted]
  grind only

private theorem wedgeRow_neg (r : Row K) (f : List Nat → K) (cols : List Nat) :
    wedgeRow r (fun rest => -f rest) cols = -wedgeRow r f cols := by
  have linear := wedgeRow_linear_input r (-1) 0 f f cols
  simp only [Semiring.zero_mul, Semiring.add_zero] at linear
  have input : (fun rest => (-1) * f rest) = fun rest => -f rest := by
    funext rest
    grind only
  rw [input] at linear
  rw [linear]
  grind only

private theorem wedgeRow_swap_columns (r : Row K) (f : List Nat → K)
    (alternates : ∀ (front back : List Nat) (j k : Nat),
      f (front ++ j :: k :: back) = -f (front ++ k :: j :: back))
    (front back : List Nat) (j k : Nat) :
    wedgeRow r f (front ++ j :: k :: back) = -wedgeRow r f (front ++ k :: j :: back) := by
  induction front generalizing f with
  | nil =>
    have last : (fun rest => f (j::k::rest)) = fun rest => -f (k::j::rest) :=
      funext (fun rest => alternates [] rest j k)
    simp only [List.nil_append, wedgeRow, last, wedgeRow_neg]
    grind only
  | cons h front ih =>
    have afterHead (a b : List Nat) (s t : Nat) :
        f (h :: (a ++ s :: t :: b)) = -f (h :: (a ++ t :: s :: b)) :=
      alternates (h::a) b s t
    simp only [List.cons_append, wedgeRow, alternates front back j k,
      ih (fun rest => f (h::rest)) afterHead]
    grind only

private theorem minor_swap_columns (rows : List (Row K)) (front back : List Nat) (j k : Nat) :
    minor rows (front ++ j :: k :: back) = -minor rows (front ++ k :: j :: back) := by
  induction rows generalizing front back j k with
  | nil =>
    have left : (front ++ j :: k :: back).isEmpty = false := by cases front <;> rfl
    have right : (front ++ k :: j :: back).isEmpty = false := by cases front <;> rfl
    change (if (front ++ j :: k :: back).isEmpty then (1 : K) else 0) =
      -(if (front ++ k :: j :: back).isEmpty then (1 : K) else 0)
    simp only [left, right, Bool.false_eq_true, ite_false]
    grind only
  | cons r rs ih => exact wedgeRow_swap_columns r (minor rs) ih front back j k

private theorem minor_move_row (before middle after : List (Row K)) (r : Row K) (cols : List Nat) :
    minor (before ++ middle ++ r :: after) cols =
      (-1)^middle.length * minor (before ++ r :: middle ++ after) cols := by
  induction middle generalizing before with
  | nil =>
    simp only [List.append_nil, List.append_assoc, List.singleton_append, List.length_nil,
      Semiring.pow_zero, Semiring.one_mul]
  | cons x middle ih =>
    have shift := ih (before++[x])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at shift
    simp only [List.append_assoc, List.cons_append]
    rw [shift, minor_swap_rows]
    simp only [List.length_cons, Semiring.pow_succ]
    grind only

private theorem minor_move_column (rows : List (Row K)) (before middle after : List Nat) (j : Nat) :
    minor rows (before ++ middle ++ j :: after) =
      (-1)^middle.length * minor rows (before ++ j :: middle ++ after) := by
  induction middle generalizing before with
  | nil =>
    simp only [List.append_nil, List.append_assoc, List.singleton_append, List.length_nil,
      Semiring.pow_zero, Semiring.one_mul]
  | cons k middle ih =>
    have shift := ih (before++[k])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at shift
    simp only [List.append_assoc, List.cons_append]
    rw [shift, minor_swap_columns]
    simp only [List.length_cons, Semiring.pow_succ]
    grind only

private theorem minor_delete_identity (front back : List (Row K)) (first last : List Nat)
    (j : Nat) (aligned : front.length = first.length) (distinct : j ∉ first++last) :
    minor (front ++ identityRows K j :: back) (first ++ j :: last) =
      minor (front++back) (first++last) := by
  have movedRow := minor_move_row [] front back (identityRows K j) (first ++ j :: last)
  have movedCol := minor_move_column (identityRows K j :: front ++ back) [] first last j
  simp only [List.nil_append, List.cons_append] at movedRow movedCol
  rw [movedRow, movedCol]
  have rest : wedgeRow (identityRows K j)
      (fun cols => minor (front++back) (j::cols)) (first++last) = 0 := by
    apply wedgeRow_zero_on_columns
    intro k hk
    have different : j ≠ k := fun h => distinct (h ▸ hk)
    simp [identityRows, different]
  rw [minor_cons, wedgeRow, rest, aligned, ← Semiring.mul_assoc, ← CommSemiring.mul_pow,
    show (-1 : K)*(-1) = 1 by grind only, Semiring.one_pow]
  simp only [identityRows, ite_true, Semiring.one_mul]
  grind only

private def filledRows (rows : Nat → Row K) (s : Coloring) (j : Nat) : Row K :=
  if s j then identityRows K j else rows j

private theorem minor_filledRows (rows : Nat → Row K) (s : Coloring) (prefixRows rest : List Nat)
    (distinct : (prefixRows++rest).Nodup) :
    minor (prefixRows.map rows ++ rest.map (filledRows rows s)) (prefixRows++rest) =
      minor (prefixRows.map rows ++ selectRows rest s rows) (prefixRows ++ rest.filter (fun j => !(s j))) := by
  induction rest generalizing prefixRows with
  | nil => rfl
  | cons j rest ih =>
    cases bit : s j
    · have step := ih (prefixRows++[j])
        (by simpa only [List.append_assoc, List.singleton_append] using distinct)
      simpa only [selectRows, List.filter_cons, List.map_cons, List.map_append, List.map_singleton,
        List.map_nil, List.nil_append, List.append_assoc, List.singleton_append, List.cons_append,
        filledRows, bit, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] using step
    · have absent : j ∉ prefixRows++rest := by
        have parts := List.nodup_append.mp distinct
        have notFirst : j ∉ prefixRows := fun mem => parts.2.2 _ mem _ List.mem_cons_self rfl
        have notLast := (List.nodup_cons.mp parts.2.1).1
        intro mem
        exact (List.mem_append.mp mem).elim notFirst notLast
      have step := ih prefixRows (by
        exact distinct.sublist ((List.sublist_cons_self j rest).append_left prefixRows))
      simp only [List.map_cons, filledRows, bit, ite_true]
      rw [minor_delete_identity _ _ _ _ _ (List.length_map ..) absent]
      simpa only [selectRows, List.filter_cons, bit, Bool.not_true, Bool.false_eq_true, ite_false]
        using step

private def differenceRow (K : Type) [CommRing K] (rows : Nat → Row K) (j : Nat) : Row K :=
  fun k => rows j k - identityRows K j k

private def partialRows (rows : Nat → Row K) (active : Nat) (s : Coloring) (j : Nat) : Row K :=
  if j ≤ active then filledRows rows s j else differenceRow K rows j

private theorem partialRows_off (rows : Nat → Row K) (m j : Nat) (apart : j ≠ m+1)
    (s : Coloring) (bit : Bool) :
    partialRows rows (m+1) (setColor (m+1) bit s) j = partialRows rows m s j := by
  have equivalent : (j ≤ m+1) = (j ≤ m) := propext ⟨fun h => by omega, fun h => by omega⟩
  simp only [partialRows, equivalent, filledRows, setColor_off _ _ _ _ apart]

private theorem range_split_site (width j : Nat) (bound : j ≤ width) :
    List.range (width+1) = List.range j ++ [j] ++ List.range' (j+1) (width-j) := by
  calc
    _ = List.range (j+1) ++ List.range' (j+1) (width-j) := by
      have join := List.range'_append_1 (s := 0) (m := j+1) (n := width-j)
      simp only [Nat.zero_add, show j+1+(width-j) = width+1 by omega, ← List.range_eq_range'] at join
      exact join.symm
    _ = _ := by rw [List.range_succ]

private theorem partialRows_close (a : K) (rows : Nat → Row K) (width m : Nat) (bound : m+1 ≤ width)
    (s : Coloring) :
    quantumWeight a false *
        minor ((List.range (width+1)).map (partialRows rows (m+1) (setColor (m+1) false s)))
          (List.range (width+1)) +
      quantumWeight a true *
        minor ((List.range (width+1)).map (partialRows rows (m+1) (setColor (m+1) true s)))
          (List.range (width+1)) =
    a * minor ((List.range (width+1)).map (partialRows rows m s)) (List.range (width+1)) := by
  let indices := List.range (width+1)
  let pre := List.range (m+1)
  let post := List.range' (m+1+1) (width-(m+1))
  let front := pre.map (partialRows rows m s)
  let back := post.map (partialRows rows m s)
  have same (is : List Nat) (apart : ∀ j ∈ is, j ≠ m+1) (bit : Bool) :
      is.map (partialRows rows (m+1) (setColor (m+1) bit s)) = is.map (partialRows rows m s) :=
    List.map_congr_left (fun j hj => partialRows_off rows m j (apart j hj) s bit)
  have preApart (j : Nat) (mem : j ∈ pre) : j ≠ m+1 := by
    have before := List.mem_range.mp mem
    omega
  have postApart (j : Nat) (mem : j ∈ post) : j ≠ m+1 := by
    have after := (List.mem_range'_1.mp mem).1
    omega
  have replaced (bit : Bool) :
      indices.map (partialRows rows (m+1) (setColor (m+1) bit s)) =
        front ++ (if bit then identityRows K (m+1) else rows (m+1)) :: back := by
    change (List.range (width+1)).map _ = _
    rw [range_split_site width (m+1) bound]
    simp only [List.map_append, List.append_assoc, List.singleton_append, List.map_cons]
    rw [same pre preApart bit, same post postApart bit]
    simp only [partialRows, Nat.le_refl, ite_true, filledRows, setColor_at]
    rfl
  have closed :
      indices.map (partialRows rows m s) = front ++ differenceRow K rows (m+1) :: back := by
    change (List.range (width+1)).map _ = _
    rw [range_split_site width (m+1) bound]
    simp only [List.map_append, List.append_assoc, List.singleton_append, List.map_cons]
    have center : partialRows rows m s (m+1) = differenceRow K rows (m+1) :=
      ite_eq_right (by omega)
    rw [center]
  change quantumWeight a false * minor (indices.map _) indices +
    quantumWeight a true * minor (indices.map _) indices = a * minor (indices.map _) indices
  rw [replaced false, replaced true, closed]
  have linear : differenceRow K rows (m+1) = fun k =>
      1 * rows (m+1) k + (-1) * identityRows K (m+1) k := by
    funext k
    unfold differenceRow
    grind only
  rw [linear, minor_linear_row]
  simp only [quantumWeight, Bool.false_eq_true, ite_false, ite_true]
  grind only

/-- The marked row is the first row of the Fox matrix. All other rows are
the corresponding fixed-color equations. -/
def borderedRows (K : Type) [CommRing K] (rows : Nat → Row K) (j : Nat) : Row K :=
  if j = 0 then rows j else differenceRow K rows j

private theorem markedSum_partialRows (a : K) (rows : Nat → Row K) (width active : Nat)
    (bound : active ≤ width) :
    markedSum a active (fun s => minor ((List.range (width+1)).map (partialRows rows active s))
      (List.range (width+1))) =
    a^active * minor ((List.range (width+1)).map (borderedRows K rows)) (List.range (width+1)) := by
  induction active with
  | zero =>
    simp only [markedSum, Semiring.pow_zero, Semiring.one_mul]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [partialRows, Nat.le_zero, filledRows, Bool.false_eq_true, ite_false, borderedRows]
  | succ m ih =>
    unfold markedSum
    have contract := funext (partialRows_close a rows width m bound)
    rw [contract, markedSum_scale, ih (by omega), Semiring.pow_succ]
    grind only

/-- The determinant of the bordered fixed-color equations for the
unreduced Fox matrix. -/
def borderedFoxDeterminant (K : Type) [CommRing K] (w : BraidWord n) : K :=
  minor ((List.range (n+1)).map (borderedRows K (foxMatrix K w))) (List.range (n+1))

/-- The marked trace of the occupation-basis Fox action is a single
bordered determinant times the quantum factor from the unmarked sites. -/
theorem markedTrace_exteriorFox_eq_borderedDeterminant (a : K) (w : BraidWord n) :
    markedTrace a n (exteriorFoxWord w) = a^n * borderedFoxDeterminant K w := by
  rw [markedTrace_exteriorFox_eq_principalMinors]
  have filled (s : Coloring) :
      maskedMinor (n+1) (foxMatrix K w) (occupied (n+1) s) s =
        minor ((List.range (n+1)).map (partialRows (foxMatrix K w) n s)) (List.range (n+1)) := by
    have same : (List.range (n+1)).map (partialRows (foxMatrix K w) n s) =
        (List.range (n+1)).map (filledRows (foxMatrix K w) s) := by
      apply List.map_congr_left
      intro j mem
      have bound := List.mem_range.mp mem
      simp only [partialRows, show j ≤ n by omega, ite_true]
    rw [same]
    exact (minor_filledRows (foxMatrix K w) s [] _ List.nodup_range).symm
  simp only [filled, markedSum_partialRows a (foxMatrix K w) n n (Nat.le_refl n), borderedFoxDeterminant]

section IntegerCast

attribute [local instance] Ring.intCast

private theorem wedgeRow_cast (r : Row Int) (f : List Nat → Int) (cols : List Nat) :
    (Int.cast (wedgeRow r f cols) : K) =
      wedgeRow (fun j => Int.cast (r j)) (fun js => Int.cast (f js)) cols := by
  induction cols generalizing f with
  | nil => exact Ring.intCast_zero
  | cons j cols ih =>
    simp only [wedgeRow, Ring.intCast_sub, Ring.intCast_mul, ih]

private theorem minor_cast (rows : List (Row Int)) (cols : List Nat) :
    (Int.cast (minor rows cols) : K) = minor (rows.map (fun r j => Int.cast (r j))) cols := by
  induction rows generalizing cols with
  | nil =>
    cases cols <;> first | exact Ring.intCast_zero | exact Ring.intCast_one
  | cons r rs ih =>
    change (Int.cast (wedgeRow r (minor rs) cols) : K) =
      wedgeRow (fun j => Int.cast (r j)) (minor (rs.map (fun row j => Int.cast (row j)))) cols
    rw [wedgeRow_cast, funext ih]

private theorem identityRows_cast (j k : Nat) :
    (Int.cast (identityRows Int j k) : K) = identityRows K j k := by
  unfold identityRows
  split <;> simp only [Ring.intCast_one, Ring.intCast_zero]

private theorem foxRows_cast (sign : Sign) (i : Nat) (rows : Nat → Row Int) (j k : Nat) :
    (Int.cast (foxRows sign i rows j k) : K) = foxRows sign i (fun r c => Int.cast (rows r c)) j k := by
  unfold foxRows foxCrossing
  split
  · simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_sub]
    split <;> simp only [Ring.intCast_one, Ring.intCast_neg]
  · rfl

private theorem foxMatrixFrom_cast (w : BraidWord n) (rows : Nat → Row Int) (j k : Nat) :
    (Int.cast (foxMatrixFrom w rows j k) : K) =
      foxMatrixFrom w (fun r c => Int.cast (rows r c)) j k := by
  induction w generalizing j k with
  | nil => rfl
  | cons c w ih =>
    change (Int.cast (foxRows c.sign c.index.val (foxMatrixFrom w rows) j k) : K) =
      foxRows c.sign c.index.val (foxMatrixFrom w (fun r c => Int.cast (rows r c))) j k
    rw [foxRows_cast, funext (fun j => funext (ih j))]

/-- Computing the determinant after casting the integral matrix gives
the same result as casting the integral determinant. -/
theorem borderedFoxDeterminant_cast (w : BraidWord n) :
    (Int.cast (borderedFoxDeterminant Int w) : K) = borderedFoxDeterminant K w := by
  unfold borderedFoxDeterminant
  rw [minor_cast, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  funext k
  have matrix : (Int.cast (foxMatrix Int w j k) : K) = foxMatrix K w j k := by
    unfold foxMatrix
    rw [foxMatrixFrom_cast, funext (fun j => funext (identityRows_cast j))]
  change (Int.cast (borderedRows Int (foxMatrix Int w) j k) : K) =
    borderedRows K (foxMatrix K w) j k
  unfold borderedRows
  split
  · exact matrix
  · simp only [differenceRow, Ring.intCast_sub, identityRows_cast, matrix]

end IntegerCast

private theorem wedgeRow_congr (r x : Row K) (f g : List Nat → K) (cols : List Nat)
    (sameRow : ∀ j ∈ cols, r j = x j) (sameInput : ∀ js, List.Sublist js cols → f js = g js) :
    wedgeRow r f cols = wedgeRow x g cols := by
  induction cols generalizing f g with
  | nil => rfl
  | cons j cols ih =>
    rw [wedgeRow, wedgeRow, sameRow j List.mem_cons_self,
      sameInput cols (List.sublist_cons_self j cols)]
    rw [ih _ _ (fun k hk => sameRow k (List.mem_cons_of_mem _ hk))
      (fun js sub => sameInput (j::js) (sub.cons_cons j))]

private theorem minor_map_congr_on_columns {α : Type} (rows : List α) (left right : α → Row K)
    (cols : List Nat) (same : ∀ r ∈ rows, ∀ j ∈ cols, left r j = right r j) :
    minor (rows.map left) cols = minor (rows.map right) cols := by
  induction rows generalizing cols with
  | nil => rfl
  | cons r rs ih =>
    apply wedgeRow_congr _ _ _ _ _ (same r List.mem_cons_self)
    intro js sub
    exact ih js (fun x hx j hj => same x (List.mem_cons_of_mem _ hx) j (sub.subset hj))

private def replaceColumn (j : Nat) (value : Row K → K) (row : Row K) (k : Nat) : K :=
  if k = j then value row else row k

private theorem minor_replace_outside (rows : List (Row K)) (cols : List Nat) (j : Nat)
    (absent : j ∉ cols) (value : Row K → K) :
    minor (rows.map (replaceColumn j value)) cols = minor rows cols := by
  have same := minor_map_congr_on_columns rows (replaceColumn j value) id cols
    (fun r _ k mem => by
      have different : k ≠ j := fun equal => absent (equal ▸ mem)
      simp only [replaceColumn, different, ite_false, id_eq])
  simpa only [List.map_id_fun, id_eq] using same

private theorem wedgeRow_replace_outside (r : Row K) (f : List Nat → K) (cols : List Nat)
    (j : Nat) (absent : j ∉ cols) (value : Row K → K) :
    wedgeRow (replaceColumn j value r) f cols = wedgeRow r f cols := by
  apply wedgeRow_congr _ _ _ _ _ _ (fun _ _ => rfl)
  intro k mem
  have different : k ≠ j := fun equal => absent (equal ▸ mem)
  simp only [replaceColumn, different, ite_false]

private theorem minor_replace_head_linear (rows : List (Row K)) (cols : List Nat) (j : Nat)
    (absent : j ∉ cols) (left right : Row K → K) (p q : K) :
    minor (rows.map (replaceColumn j (fun r => p * left r + q * right r))) (j::cols) =
      p * minor (rows.map (replaceColumn j left)) (j::cols) +
        q * minor (rows.map (replaceColumn j right)) (j::cols) := by
  induction rows generalizing cols with
  | nil =>
    change (0 : K) = p * 0 + q * 0
    grind only
  | cons r rs ih =>
    simp only [List.map_cons, minor_cons]
    rw [wedgeRow, wedgeRow, wedgeRow]
    simp only [minor_replace_outside rs cols j absent, replaceColumn, ite_true]
    -- In the recursive term, the leading row never sees column j.
    change (p * left r + q * right r) * minor rs cols -
        wedgeRow (replaceColumn j (fun x => p * left x + q * right x) r)
          (fun js => minor (rs.map (replaceColumn j (fun x => p * left x + q * right x))) (j::js)) cols =
      p * (left r * minor rs cols - wedgeRow (replaceColumn j left r)
          (fun js => minor (rs.map (replaceColumn j left)) (j::js)) cols) +
      q * (right r * minor rs cols - wedgeRow (replaceColumn j right r)
          (fun js => minor (rs.map (replaceColumn j right)) (j::js)) cols)
    simp only [wedgeRow_replace_outside r _ cols j absent]
    have linear :
        wedgeRow r
            (fun js => minor (rs.map (replaceColumn j (fun x => p * left x + q * right x))) (j::js)) cols =
          wedgeRow r (fun js => p * minor (rs.map (replaceColumn j left)) (j::js) +
            q * minor (rs.map (replaceColumn j right)) (j::js)) cols := by
      apply wedgeRow_congr _ _ _ _ _ (fun _ _ => rfl)
      intro js sub
      exact ih js (fun mem => absent (sub.subset mem))
    rw [linear, wedgeRow_linear_input]
    grind only

private theorem minor_replace_column_linear (rows : List (Row K)) (cols : List Nat) (j : Nat)
    (distinct : cols.Nodup) (mem : j ∈ cols) (left right : Row K → K) (p q : K) :
    minor (rows.map (replaceColumn j (fun r => p * left r + q * right r))) cols =
      p * minor (rows.map (replaceColumn j left)) cols +
        q * minor (rows.map (replaceColumn j right)) cols := by
  obtain ⟨front,back,rfl⟩ := List.mem_iff_append.mp mem
  have parts := List.nodup_append.mp distinct
  have absent : j ∉ front++back := by
    intro inside
    rcases List.mem_append.mp inside with before | after
    · exact parts.2.2 _ before _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp parts.2.1).1 after
  have move (value : Row K → K) :
      minor (rows.map (replaceColumn j value)) (front++j::back) =
        (-1)^front.length * minor (rows.map (replaceColumn j value)) (j::(front++back)) := by
    simpa only [List.nil_append, List.cons_append] using
      minor_move_column (rows.map (replaceColumn j value)) [] front back j
  rw [move, move left, move right, minor_replace_head_linear _ _ _ absent]
  grind only

private theorem wedgeRow_repeat_columns (r : Row K) (f : List Nat → K)
    (zero : ∀ (front back : List Nat) (j : Nat), f (front ++ j :: j :: back) = 0)
    (front back : List Nat) (j : Nat) :
    wedgeRow r f (front ++ j :: j :: back) = 0 := by
  induction front generalizing f with
  | nil =>
    have last : (fun rest => f (j::j::rest)) = fun _ => 0 :=
      funext (fun rest => zero [] rest j)
    simp only [List.nil_append, wedgeRow, last, wedgeRow_zero_input]
    grind only
  | cons h front ih =>
    have afterHead (a b : List Nat) (k : Nat) : f (h :: (a ++ k :: k :: b)) = 0 :=
      zero (h::a) b k
    simp only [List.cons_append, wedgeRow, zero front back j,
      ih (fun rest => f (h::rest)) afterHead]
    grind only

private theorem minor_repeat_columns (rows : List (Row K)) (front back : List Nat) (j : Nat) :
    minor rows (front ++ j :: j :: back) = 0 := by
  induction rows generalizing front back j with
  | nil =>
    cases front <;> rfl
  | cons r rs ih => exact wedgeRow_repeat_columns r (minor rs) ih front back j

private theorem minor_duplicate_columns (rows : List (Row K)) (front middle back : List Nat) (j : Nat) :
    minor rows (front ++ j :: (middle ++ j :: back)) = 0 := by
  have move := minor_move_column rows (front++[j]) middle back j
  simp only [List.append_assoc, List.cons_append, List.nil_append] at move
  rw [move, minor_repeat_columns, Semiring.mul_zero]

private theorem wedgeRow_reindex_columns (r : Row K) (g : Nat → Nat) (f : List Nat → K) (cols : List Nat) :
    wedgeRow (r ∘ g) (fun js => f (js.map g)) cols = wedgeRow r f (cols.map g) := by
  induction cols generalizing f with
  | nil => rfl
  | cons j cols ih =>
    simp only [List.map_cons, wedgeRow, Function.comp_apply]
    rw [ih (fun js => f (g j::js))]

private theorem minor_reindex_columns (rows : List (Row K)) (g : Nat → Nat) (cols : List Nat) :
    minor (rows.map (fun r => r ∘ g)) cols = minor rows (cols.map g) := by
  induction rows generalizing cols with
  | nil =>
    cases cols <;> rfl
  | cons r rs ih =>
    change wedgeRow (r ∘ g) (minor (rs.map (fun row => row ∘ g))) cols =
      wedgeRow r (minor rs) (cols.map g)
    rw [funext ih, wedgeRow_reindex_columns]

private theorem minor_copy_column (rows : List (Row K)) (cols : List Nat) (i j : Nat)
    (hi : i ∈ cols) (hj : j ∈ cols) :
    minor (rows.map (replaceColumn j (fun r => r i))) cols =
      if i = j then minor rows cols else 0 := by
  let g (k : Nat) := if k = j then i else k
  have copy (r : Row K) : replaceColumn j (fun r => r i) r = r ∘ g := by
    funext k
    by_cases same : k = j <;> simp [replaceColumn, g, Function.comp, same]
  rw [funext copy, minor_reindex_columns]
  by_cases same : i = j
  · subst i
    have unchanged : g = id := by
      funext k
      by_cases equal : k = j
      · simp [g, equal]
      · simp [g, equal]
    rw [unchanged]
    simp only [List.map_id_fun, id_eq, ite_true]
  · obtain ⟨front,back,rfl⟩ := List.mem_iff_append.mp hj
    simp only [same, ite_false, List.map_append, List.map_cons, show g j = i from ite_eq_left rfl]
    have either : i ∈ front ∨ i ∈ back := by
      rcases List.mem_append.mp hi with h | h
      · exact .inl h
      · exact .inr ((List.mem_cons.mp h).resolve_left same)
    rcases either with before | after
    · obtain ⟨initial,middle,rfl⟩ := List.mem_iff_append.mp before
      simp only [List.map_append, List.map_cons, g, same, ite_false, List.append_assoc, List.cons_append]
      exact minor_duplicate_columns rows _ _ _ i
    · obtain ⟨middle,last,rfl⟩ := List.mem_iff_append.mp after
      simp only [List.map_append, List.map_cons, g, same, ite_false]
      exact minor_duplicate_columns rows _ _ _ i

private theorem minor_replace_column_sum {α : Type} (rows : List (Row K)) (cols : List Nat)
    (j : Nat) (distinct : cols.Nodup) (mem : j ∈ cols) (indices : List α) (value : α → Row K → K) :
    minor (rows.map (replaceColumn j (fun r => sumOver indices (fun x => value x r)))) cols =
      sumOver indices (fun x => minor (rows.map (replaceColumn j (value x))) cols) := by
  induction indices with
  | nil =>
    apply minor_zero_at_column _ _ j _ mem
    intro r hr
    obtain ⟨raw,_,rfl⟩ := List.mem_map.mp hr
    simp only [replaceColumn, ite_true, sumOver, List.foldr_nil]
  | cons x indices ih =>
    change minor (rows.map (replaceColumn j (fun r => value x r + sumOver indices (fun y => value y r)))) cols =
      minor (rows.map (replaceColumn j (value x))) cols +
        sumOver indices (fun y => minor (rows.map (replaceColumn j (value y))) cols)
    have linear := minor_replace_column_linear rows cols j distinct mem (value x)
      (fun r => sumOver indices (fun y => value y r)) 1 1
    simpa only [Semiring.one_mul, ih] using linear

private theorem sumOver_congr_on {α : Type} (indices : List α) (f g : α → K)
    (same : ∀ j ∈ indices, f j = g j) : sumOver indices f = sumOver indices g := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    change f j + sumOver js f = g j + sumOver js g
    rw [same j List.mem_cons_self, ih (fun x hx => same x (List.mem_cons_of_mem j hx))]

/-- If every row annihilates a vector, the determinant annihilates each
coordinate of the vector. This is the homogeneous Cramer identity over
an arbitrary commutative ring. -/
theorem minor_mul_coordinate_eq_zero_of_kernel (rows : List (Row K)) (cols : List Nat)
    (distinct : cols.Nodup) (v : Nat → K)
    (kernel : ∀ r ∈ rows, sumOver cols (fun i => r i * v i) = 0) (j : Nat) (mem : j ∈ cols) :
    minor rows cols * v j = 0 := by
  let product (r : Row K) := sumOver cols (fun i => r i * v i)
  have vanishes : minor (rows.map (replaceColumn j product)) cols = 0 := by
    apply minor_zero_at_column _ _ j _ mem
    intro r hr
    obtain ⟨raw,inRows,rfl⟩ := List.mem_map.mp hr
    exact (ite_eq_left rfl).trans (kernel raw inRows)
  have term (i : Nat) (hi : i ∈ cols) :
      minor (rows.map (replaceColumn j (fun r => r i * v i))) cols =
        if i = j then minor rows cols * v i else 0 := by
    have linear := minor_replace_column_linear rows cols j distinct mem (fun r => r i)
      (fun r => r i) (v i) 0
    rw [minor_copy_column rows cols i j hi mem] at linear
    simp only [Semiring.zero_mul, Semiring.add_zero, CommSemiring.mul_comm (v i)] at linear
    exact linear.trans (by by_cases same : i = j <;> simp [same, Semiring.zero_mul])
  have expand := minor_replace_column_sum rows cols j distinct mem cols (fun i r => r i * v i)
  rw [sumOver_congr_on _ _ _ term,
    sumOver_single (fun i => minor rows cols * v i) j cols distinct, ite_eq_left mem] at expand
  exact expand.symm.trans vanishes

end Jones.TemperleyLiebZero.Tensor
