import Proofs.FoxIntegralDeterminant

/-!
# Constant Fox colorings of unit-Jones knots

The integral bordered determinant is a unit. The homogeneous Cramer
identity therefore makes each coordinate of a based fixed coloring zero.
-/

namespace Jones.TemperleyLiebZero.Tensor

open Lean.Grind FiniteRingSum

variable {K : Type} [CommRing K]

attribute [local instance] Ring.intCast

/-- Top-to-bottom Fox color propagation using the forward crossing rule
`(x,y) ↦ (y,2*y-x)` at a positive crossing. -/
def foxColorWord (w : BraidWord n) (colors : Nat → K) : Nat → K :=
  w.foldl (fun v c => foxCrossing c.sign.flip c.index.val v) colors

private def inverseFoxColorWord (w : BraidWord n) (colors : Nat → K) : Nat → K :=
  w.foldr (fun c v => foxCrossing c.sign c.index.val v) colors

private theorem foxCrossing_flip_cancel (sign : Sign) (i : Nat) (v : Nat → K) :
    foxCrossing sign i (foxCrossing sign.flip i v) = v := by
  funext j
  have different : i ≠ i+1 := by omega
  by_cases left : j = i
  · subst j
    cases sign <;> simp only [foxCrossing, Sign.flip, true_or, or_true, ite_true,
      reduceCtorEq, ite_false] <;> grind only
  by_cases right : j = i+1
  · subst j
    cases sign <;> simp only [foxCrossing, Sign.flip, true_or, or_true, ite_true,
      reduceCtorEq, ite_false] <;> grind only
  simp only [foxCrossing, left, right, or_false, ite_false]

private theorem inverseFoxColorWord_cancel (w : BraidWord n) (v : Nat → K) :
    inverseFoxColorWord w (foxColorWord w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih =>
    change foxCrossing c.sign c.index.val
      (inverseFoxColorWord w (foxColorWord w (foxCrossing c.sign.flip c.index.val v))) = v
    rw [ih, foxCrossing_flip_cancel]

private theorem foxColorWord_off (w : BraidWord n) (v : Nat → K) (j : Nat) (outside : n < j) :
    foxColorWord w v j = v j := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih =>
    change foxColorWord w (foxCrossing c.sign.flip c.index.val v) j = _
    have bound := c.index.isLt
    rw [ih]
    simp only [foxCrossing, show j ≠ c.index.val by omega, show j ≠ c.index.val+1 by omega,
      or_false, ite_false]

private theorem foxCrossing_sub_constant (sign : Sign) (i : Nat) (v : Nat → K) (c : K) :
    foxCrossing sign i (fun j => v j-c) = fun j => foxCrossing sign i v j-c := by
  funext j
  unfold foxCrossing
  split <;> grind only

private theorem inverseFoxColorWord_sub_constant (w : BraidWord n) (v : Nat → K) (a : K) :
    inverseFoxColorWord w (fun j => v j-a) = fun j => inverseFoxColorWord w v j-a := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change foxCrossing c.sign c.index.val (inverseFoxColorWord w (fun j => v j-a)) =
      fun j => foxCrossing c.sign c.index.val (inverseFoxColorWord w v) j-a
    rw [ih, foxCrossing_sub_constant]

private theorem sumOver_scale (indices : List Nat) (a : K) (f : Nat → K) :
    sumOver indices (fun j => a*f j) = a*sumOver indices f := by
  simpa only [CommSemiring.mul_comm a] using sumOver_mul indices f a

private theorem sumOver_sub (indices : List Nat) (f g : Nat → K) :
    sumOver indices (fun j => f j-g j) = sumOver indices f-sumOver indices g := by
  induction indices with
  | nil =>
    change (0 : K) = 0-0
    grind only
  | cons j js ih =>
    change f j-g j+sumOver js (fun j => f j-g j) = f j+sumOver js f-(g j+sumOver js g)
    rw [ih]
    grind only

private def rowProduct (cols : List Nat) (r : Row K) (v : Nat → K) : K :=
  sumOver cols (fun k => r k*v k)

private theorem rowProduct_foxRows (cols : List Nat) (sign : Sign) (i : Nat)
    (rows : Nat → Row K) (v : Nat → K) (j : Nat) :
    rowProduct cols (foxRows sign i rows j) v =
      foxCrossing sign i (fun k => rowProduct cols (rows k) v) j := by
  let a : K := if sign = .positive then 1 else -1
  by_cases affected : j = i ∨ j = i+1
  · simp only [rowProduct, foxRows, foxCrossing, affected, ite_true]
    change sumOver cols (fun k => (rows j k + a*(rows i k-rows (i+1) k))*v k) =
      sumOver cols (fun k => rows j k*v k) +
        a * (sumOver cols (fun k => rows i k*v k) - sumOver cols (fun k => rows (i+1) k*v k))
    have expand (k : Nat) : (rows j k+a*(rows i k-rows (i+1) k))*v k =
        rows j k*v k+a*(rows i k*v k-rows (i+1) k*v k) := by grind only
    simp only [expand, sumOver_add, sumOver_scale, sumOver_sub]
  · simp only [rowProduct, foxRows, foxCrossing, affected, ite_false]

private theorem rowProduct_foxMatrixFrom (w : BraidWord n) (cols : List Nat) (rows : Nat → Row K)
    (v : Nat → K) (j : Nat) :
    rowProduct cols (foxMatrixFrom w rows j) v =
      inverseFoxColorWord w (fun k => rowProduct cols (rows k) v) j := by
  induction w generalizing j with
  | nil => rfl
  | cons c w ih =>
    change rowProduct cols (foxRows c.sign c.index.val (foxMatrixFrom w rows) j) v =
      foxCrossing c.sign c.index.val (inverseFoxColorWord w (fun k => rowProduct cols (rows k) v)) j
    rw [rowProduct_foxRows, funext ih]

private theorem rowProduct_identityRows (cols : List Nat) (distinct : cols.Nodup) (j : Nat)
    (mem : j ∈ cols) (v : Nat → K) :
    rowProduct cols (identityRows K j) v = v j := by
  have coefficient (k : Nat) : identityRows K j k*v k = if k = j then v k else 0 := by
    by_cases same : k = j
    · subst k
      simp [identityRows, Semiring.one_mul]
    · simp [identityRows, same, Ne.symm same, Semiring.zero_mul]
  simp only [rowProduct, coefficient, sumOver_single v j cols distinct, mem, ite_true]

private theorem inverseFoxColorWord_congr (w : BraidWord n) (v u : Nat → K)
    (same : ∀ k < n+1, v k = u k) (j : Nat) (bound : j < n+1) :
    inverseFoxColorWord w v j = inverseFoxColorWord w u j := by
  induction w generalizing j with
  | nil => exact same j bound
  | cons c w ih =>
    change foxCrossing c.sign c.index.val (inverseFoxColorWord w v) j =
      foxCrossing c.sign c.index.val (inverseFoxColorWord w u) j
    have left := Nat.lt_trans c.index.isLt (Nat.lt_succ_self n)
    have right := Nat.succ_lt_succ c.index.isLt
    simp only [foxCrossing, ih j bound, ih c.index.val left, ih (c.index.val+1) right]

private theorem rowProduct_foxMatrix (w : BraidWord n) (v : Nat → K) (j : Nat) (inside : j < n+1) :
    rowProduct (List.range (n+1)) (foxMatrix K w j) v = inverseFoxColorWord w v j := by
  rw [foxMatrix, rowProduct_foxMatrixFrom]
  apply inverseFoxColorWord_congr w
  · intro k hk
    exact rowProduct_identityRows _ List.nodup_range k (List.mem_range.mpr hk) v
  · exact inside

private theorem borderedRows_annihilate (w : BraidWord n) (u : Nat → K) (zero : u 0 = 0)
    (fixed : inverseFoxColorWord w u = u) (j : Nat) (inside : j < n+1) :
    rowProduct (List.range (n+1)) (borderedRows K (foxMatrix K w) j) u = 0 := by
  by_cases marked : j = 0
  · subst j
    simp only [borderedRows, ite_true, rowProduct_foxMatrix w u 0 inside, fixed, zero]
  · rw [borderedRows, ite_eq_right marked]
    change sumOver (List.range (n+1))
      (fun k => (foxMatrix K w j k - identityRows K j k)*u k) = 0
    have linear (k : Nat) : (foxMatrix K w j k - identityRows K j k)*u k =
      foxMatrix K w j k*u k - identityRows K j k*u k := by grind only
    simp only [linear, sumOver_sub]
    change rowProduct _ (foxMatrix K w j) u - rowProduct _ (identityRows K j) u = 0
    rw [rowProduct_foxMatrix w u j inside,
      rowProduct_identityRows _ List.nodup_range j (List.mem_range.mpr inside), fixed]
    grind only

/-- Over every commutative coefficient ring, every Fox coloring of a
unit-Jones knot is constant on its strands. -/
theorem foxColorWord_constant_of_unitJones {w : BraidWord n} (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) (colors : Nat → K)
    (fixed : ∀ j < n+1, foxColorWord w colors j = colors j)
    (j : Nat) (inside : j < n+1) : colors j = colors 0 := by
  have whole : foxColorWord w colors = colors := by
    funext k
    by_cases bound : k < n+1
    · exact fixed k bound
    · exact foxColorWord_off w colors k (by omega)
  have inverseFixed : inverseFoxColorWord w colors = colors :=
    (congrArg (inverseFoxColorWord w) whole.symm).trans (inverseFoxColorWord_cancel w colors)
  let based (k : Nat) := colors k-colors 0
  have zero : based 0 = 0 := by
    dsimp only [based]
    grind only
  have normalized : inverseFoxColorWord w based = based := by
    change inverseFoxColorWord w (fun k => colors k-colors 0) = based
    rw [inverseFoxColorWord_sub_constant, inverseFixed]
  let indices := List.range (n+1)
  let rows := indices.map (borderedRows K (foxMatrix K w))
  have annihilates (r : Row K) (mem : r ∈ rows) : sumOver indices (fun k => r k*based k) = 0 := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    exact borderedRows_annihilate w based zero normalized k (List.mem_range.mp hk)
  have coordinate := minor_mul_coordinate_eq_zero_of_kernel rows indices List.nodup_range
    based annihilates j (List.mem_range.mpr inside)
  change borderedFoxDeterminant K w * based j = 0 at coordinate
  rw [← borderedFoxDeterminant_cast] at coordinate
  have det := borderedFoxDeterminant_isUnit_of_unitJones knot unit
  rcases det with pos | neg
  · rw [pos, Ring.intCast_one, Semiring.one_mul] at coordinate
    dsimp only [based] at coordinate
    grind only
  · rw [neg, Ring.intCast_neg, Ring.intCast_one] at coordinate
    dsimp only [based] at coordinate
    grind only

/-- A nonconstant fixed Fox coloring is a certificate that a knot
has a nonunit Jones polynomial. -/
theorem not_unitJones_of_nonconstant_foxColoring {w : BraidWord n} (knot : IsKnot ⟨n,w⟩)
    (colors : Nat → K) (fixed : ∀ j < n+1, foxColorWord w colors j = colors j)
    (j : Nat) (inside : j < n+1) (different : colors j ≠ colors 0) :
    jonesCoefficient ⟨n,w⟩ ≠ oneCoefficient := by
  intro unit
  exact different (foxColorWord_constant_of_unitJones knot unit colors fixed j inside)

end Jones.TemperleyLiebZero.Tensor
