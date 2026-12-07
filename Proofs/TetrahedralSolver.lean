import Proofs.TetrahedralCounterexampleCertificate

/-!
# Solving the based tetrahedral system

Eliminate one column at a time. A column with no pivot supplies the
free coordinate of a normalized kernel vector.
-/

namespace Jones.TemperleyLiebZero.Tensor.FourSymbols

open Lean.Grind FiniteRingSum

private abbrev FieldVector (n : Nat) := Vector F4 n

private def dot (columns : List (Fin n)) (row values : FieldVector n) : F4 :=
  sumOver columns (fun j => row.get j * values.get j)

private def inKernel (rows : List (FieldVector n)) (columns : List (Fin n))
    (values : FieldVector n) : Prop :=
  ∀ row ∈ rows, dot columns row values = 0

private def reciprocal (a : F4) : F4 := a*a

private theorem mul_reciprocal (a : F4) (nonzero : a ≠ 0) : a * reciprocal a = 1 := by
  have units : ∀ j : Fin 4, F4.ofIndex j ≠ 0 → F4.ofIndex j * reciprocal (F4.ofIndex j) = 1 := by
    decide +kernel
  simpa only [F4.ofIndex_index] using units (F4.index a) (by rwa [F4.ofIndex_index])

private def columnVector (j : Fin n) : FieldVector n :=
  Vector.ofFn (fun k => if k = j then 1 else 0)

private def eliminate (j : Fin n) (pivot row : FieldVector n) : FieldVector n :=
  let multiplier := row.get j * reciprocal (pivot.get j)
  Vector.ofFn (fun k => row.get k - multiplier * pivot.get k)

private def backSubstitute (j : Fin n) (columns : List (Fin n))
    (pivot values : FieldVector n) : FieldVector n :=
  values.set j.val (-(reciprocal (pivot.get j) * dot columns pivot values)) j.isLt

private structure KernelVector (n : Nat) where
  values : FieldVector n
  free : Fin n

private def kernelVector (rows : List (FieldVector n)) : List (Fin n) → Option (KernelVector n)
  | [] => none
  | j :: columns =>
    match rows.find? (fun row => decide (row.get j ≠ 0)) with
    | none => some ⟨columnVector j,j⟩
    | some pivot =>
      (kernelVector (rows.map (eliminate j pivot)) columns).map fun found =>
        ⟨backSubstitute j columns pivot found.values,found.free⟩

private theorem dot_cons (j : Fin n) (columns : List (Fin n)) (row values : FieldVector n) :
    dot (j::columns) row values =
      row.get j * values.get j + dot columns row values := rfl

private theorem dot_congr (columns : List (Fin n)) (row v u : FieldVector n)
    (same : ∀ j ∈ columns, v.get j = u.get j) : dot columns row v = dot columns row u := by
  induction columns with
  | nil => rfl
  | cons j columns ih =>
    rw [dot_cons, dot_cons, same j List.mem_cons_self,
      ih (fun k hk => same k (List.mem_cons_of_mem _ hk))]

private theorem dot_eq_zero_of_values (columns : List (Fin n)) (row v : FieldVector n)
    (zeros : ∀ j ∈ columns, v.get j = 0) : dot columns row v = 0 := by
  induction columns with
  | nil => rfl
  | cons j columns ih =>
    rw [dot_cons, zeros j List.mem_cons_self, Semiring.mul_zero,
      ih (fun k hk => zeros k (List.mem_cons_of_mem _ hk))]
    grind only

@[simp] private theorem columnVector_get (j k : Fin n) :
    (columnVector j).get k = if k = j then 1 else 0 := by
  change (columnVector j)[k.val] = _
  rw [columnVector, Vector.getElem_ofFn]

@[simp] private theorem backSubstitute_get (j k : Fin n) (columns : List (Fin n))
    (pivot v : FieldVector n) :
    (backSubstitute j columns pivot v).get k =
      if k = j then -(reciprocal (pivot.get j) * dot columns pivot v) else v.get k := by
  change (backSubstitute j columns pivot v)[k.val] = _
  simp only [backSubstitute, Vector.getElem_set, Fin.val_inj, eq_comm (a := j)]
  rfl

private theorem eliminate_get (j k : Fin n) (pivot row : FieldVector n) :
    (eliminate j pivot row).get k =
      row.get k - (row.get j * reciprocal (pivot.get j)) * pivot.get k := by
  change (eliminate j pivot row)[k.val] = _
  rw [eliminate, Vector.getElem_ofFn]

private theorem dot_backSubstitute (j : Fin n) (columns : List (Fin n))
    (pivot row v : FieldVector n) (absent : j ∉ columns) :
    dot columns row (backSubstitute j columns pivot v) = dot columns row v := by
  apply dot_congr
  intro k hk
  have different : k ≠ j := fun same => absent (same ▸ hk)
  simp only [backSubstitute_get, different, ite_false]

private theorem pivot_backSubstitute (j : Fin n) (columns : List (Fin n))
    (pivot v : FieldVector n) (absent : j ∉ columns) (nonzero : pivot.get j ≠ 0) :
    dot (j::columns) pivot (backSubstitute j columns pivot v) = 0 := by
  rw [dot_cons, backSubstitute_get, dot_backSubstitute _ _ _ _ _ absent]
  simp only [ite_true]
  have inverse := mul_reciprocal (pivot.get j) nonzero
  grind only

private theorem dot_eliminate (j : Fin n) (columns : List (Fin n))
    (pivot row v : FieldVector n) :
    dot columns (eliminate j pivot row) v =
      dot columns row v - (row.get j * reciprocal (pivot.get j)) * dot columns pivot v := by
  induction columns with
  | nil =>
    change (0 : F4) = 0 - (row.get j * reciprocal (pivot.get j)) * 0
    grind only
  | cons k columns ih =>
    simp only [dot_cons, ih, eliminate_get]
    grind only

private theorem dot_eliminate_tail (j : Fin n) (columns : List (Fin n))
    (pivot row v : FieldVector n) (nonzero : pivot.get j ≠ 0) :
    dot columns (eliminate j pivot row) v =
      dot (j::columns) row v - (row.get j * reciprocal (pivot.get j)) * dot (j::columns) pivot v := by
  rw [dot_eliminate, dot_cons, dot_cons]
  have inverse := mul_reciprocal (pivot.get j) nonzero
  grind only

private theorem kernel_eliminate {rows : List (FieldVector n)} {columns : List (Fin n)} {j : Fin n}
    {pivot v : FieldVector n} (member : pivot ∈ rows) (nonzero : pivot.get j ≠ 0)
    (fixed : inKernel rows (j::columns) v) :
    inKernel (rows.map (eliminate j pivot)) columns v := by
  intro row valid
  obtain ⟨source,inRows,rfl⟩ := List.mem_map.mp valid
  rw [dot_eliminate_tail _ _ _ _ _ nonzero, fixed source inRows, fixed pivot member]
  grind only

private theorem kernel_backSubstitute {rows : List (FieldVector n)} {columns : List (Fin n)} {j : Fin n}
    {pivot v : FieldVector n} (absent : j ∉ columns) (nonzero : pivot.get j ≠ 0)
    (fixed : inKernel (rows.map (eliminate j pivot)) columns v) :
    inKernel rows (j::columns) (backSubstitute j columns pivot v) := by
  intro row member
  have tail := fixed (eliminate j pivot row) (List.mem_map_of_mem member)
  rw [← dot_backSubstitute j columns pivot (eliminate j pivot row) v absent,
    dot_eliminate_tail _ _ _ _ _ nonzero, pivot_backSubstitute _ _ _ _ absent nonzero] at tail
  grind only

private def kernelResult (rows : List (FieldVector n)) (columns : List (Fin n)) :
    Option (KernelVector n) → Prop
  | none => ∀ v, inKernel rows columns v → ∀ j ∈ columns, v.get j = 0
  | some found =>
    inKernel rows columns found.values ∧ found.free ∈ columns ∧ found.values.get found.free = 1

private theorem kernelVector_correct (rows : List (FieldVector n)) (columns : List (Fin n))
    (distinct : columns.Nodup) : kernelResult rows columns (kernelVector rows columns) := by
  induction columns generalizing rows with
  | nil =>
    intro v _ j membership
    cases membership
  | cons j columns ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp distinct
    unfold kernelVector
    cases found : rows.find? (fun row => decide (row.get j ≠ 0)) with
    | none =>
      refine ⟨?_,List.mem_cons_self,by simp⟩
      intro row member
      have zero : row.get j = 0 := by
        have notPivot := List.find?_eq_none.mp found row member
        simpa using notPivot
      have tail := dot_eq_zero_of_values columns row (columnVector j) (fun k hk => by
        have different : k ≠ j := fun equal => absent (equal ▸ hk)
        simp only [columnVector_get, different, ite_false])
      rw [dot_cons, zero, tail]
      grind only
    | some pivot =>
      have nonzero : pivot.get j ≠ 0 := _root_.of_decide_eq_true
        (List.find?_some (p := fun row : FieldVector n => decide (row.get j ≠ 0)) found)
      have member : pivot ∈ rows := List.mem_of_find?_eq_some found
      have recResult := ih (rows.map (eliminate j pivot)) distinct
      change kernelResult rows (j::columns)
        ((kernelVector (rows.map (eliminate j pivot)) columns).map fun found =>
          ⟨backSubstitute j columns pivot found.values,found.free⟩)
      cases rest : kernelVector (rows.map (eliminate j pivot)) columns with
      | none =>
        rw [rest] at recResult
        simp only [Option.map_none, kernelResult]
        intro v fixed k membership
        have tail := kernel_eliminate member nonzero fixed
        have zeros := recResult v tail
        rcases List.mem_cons.mp membership with rfl | inTail
        · have pivotZero := fixed pivot member
          rw [dot_cons, dot_eq_zero_of_values columns pivot v zeros] at pivotZero
          have inverse := mul_reciprocal (pivot.get k) nonzero
          grind only
        · exact zeros k inTail
      | some found =>
        rw [rest] at recResult
        simp only [Option.map_some, kernelResult]
        obtain ⟨fixed,freeIn,one⟩ := recResult
        refine ⟨kernel_backSubstitute absent nonzero fixed, List.mem_cons_of_mem _ freeIn, ?_⟩
        have different : found.free ≠ j := fun equal => absent (equal ▸ freeIn)
        simpa only [backSubstitute_get, different, ite_false] using one

private def readColors (v : FieldVector n) (k : Nat) : F4 :=
  if h : k < n then v.get ⟨k,h⟩ else 0

@[simp] private theorem readColors_get (v : FieldVector n) (k : Fin n) :
    readColors v k.val = v.get k := by simp [readColors, k.isLt]

private def vectorCrossing (c : Crossing n) (v : FieldVector (n+1)) : FieldVector (n+1) :=
  Vector.ofFn fun k => paletteCrossing (affine F4.generator) (affine F4.generatorInverse)
    c.sign c.index.val (readColors v) k.val

private theorem vectorCrossing_get (c : Crossing n) (v : FieldVector (n+1)) (k : Fin (n+1)) :
    (vectorCrossing c v).get k = paletteCrossing (affine F4.generator) (affine F4.generatorInverse)
      c.sign c.index.val (readColors v) k.val := by
  change (vectorCrossing c v)[k.val] = _
  rw [vectorCrossing, Vector.getElem_ofFn]

private def vectorWord (w : BraidWord n) (v : FieldVector (n+1)) : FieldVector (n+1) :=
  w.foldl (fun u c => vectorCrossing c u) v

private theorem vectorWord_get (w : BraidWord n) (v : FieldVector (n+1)) (k : Fin (n+1)) :
    (vectorWord w v).get k = tetrahedralWord w (readColors v) k.val := by
  induction w generalizing v with
  | nil => exact (readColors_get v k).symm
  | cons c w ih =>
    change (vectorWord w (vectorCrossing c v)).get k =
      paletteWord (affine F4.generator) (affine F4.generatorInverse) w
        (paletteCrossing (affine F4.generator) (affine F4.generatorInverse) c.sign c.index.val (readColors v)) k.val
    rw [ih]
    apply paletteWord_congr _ _ _ _ _ _ k.val k.isLt
    intro j inside
    rw [readColors_get _ ⟨j,inside⟩, vectorCrossing_get]

private theorem readColors_columnVector (j : Fin n) :
    readColors (columnVector j) = fun k => if k = j.val then 1 else 0 := by
  funext k
  by_cases inside : k < n
  · have eq : (⟨k,inside⟩ : Fin n) = j ↔ k = j.val := Fin.val_inj.symm
    simp only [readColors, inside, dite_true, columnVector_get, eq]
  · have different : k ≠ j.val := by have bound := j.isLt; omega
    simp only [readColors, inside, dite_false, different, ite_false]

private theorem vectorWord_columnVector (w : BraidWord n) (i j : Fin (n+1)) :
    (vectorWord w (columnVector j)).get i = tetrahedralMatrix w i.val j.val := by
  rw [vectorWord_get, readColors_columnVector]
  rfl

private def fixedRows (w : BraidWord n) : List (FieldVector (n+1)) :=
  let columns : Vector (FieldVector (n+1)) (n+1) :=
    Vector.ofFn (fun j => vectorWord w (columnVector j))
  columnVector 0 :: (List.finRange (n+1)).map fun i =>
    Vector.ofFn (fun j => (columns.get j).get i - (columnVector j).get i)

private theorem fixedRows_col_entry (w : BraidWord n) (i j : Fin (n+1)) :
    (Vector.ofFn (n := n+1)
      (fun j => ((Vector.ofFn (fun k => vectorWord w (columnVector k))).get j).get i -
        (columnVector j).get i)).get j =
      tetrahedralMatrix w i.val j.val - (if i.val = j.val then 1 else 0) := by
  change (Vector.ofFn (n := n+1) (fun j =>
      ((Vector.ofFn (fun k => vectorWord w (columnVector k))).get j).get i -
        (columnVector j).get i))[j.val] = _
  rw [Vector.getElem_ofFn, columnVector_get]
  have entry : (Vector.ofFn (fun k => vectorWord w (columnVector k))).get j =
      vectorWord w (columnVector j) := by
    change (Vector.ofFn (fun k => vectorWord w (columnVector k)))[j.val] = _
    rw [Vector.getElem_ofFn]
  rw [entry, vectorWord_columnVector]
  simp only [Fin.val_inj]

private theorem finRange_vals (m : Nat) :
    (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem
  · simp
  · intro j left right
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getElem_range]

private theorem sumOver_map (indices : List α) (map : α → β) (f : β → F4) :
    sumOver (indices.map map) f = sumOver indices (fun x => f (map x)) := by
  induction indices with
  | nil => rfl
  | cons x xs ih =>
    change f (map x) + sumOver (xs.map map) f = f (map x) + sumOver xs (fun x => f (map x))
    rw [ih]

private theorem dot_base_row (v : FieldVector (n+1)) :
    dot (List.finRange (n+1)) (columnVector 0) v = v.get 0 := by
  have single (j : Fin (n+1)) : (columnVector 0).get j*v.get j =
      if j = 0 then v.get j else 0 := by
    by_cases zero : j = 0
    · simp [columnVector_get, zero, Semiring.one_mul]
    · simp [columnVector_get, zero, Semiring.zero_mul]
  simp only [dot, single, sumOver_single v.get 0 _ (List.nodup_finRange (n+1)), List.mem_finRange, ite_true]

private theorem fixedRows_iff (w : BraidWord n) (v : FieldVector (n+1)) :
    inKernel (fixedRows w) (List.finRange (n+1)) v ↔
      v.get 0 = 0 ∧ ∀ i : Fin (n+1), tetrahedralWord w (readColors v) i.val = v.get i := by
  have rowIff (i : Fin (n+1)) :
      dot (List.finRange (n+1))
          (Vector.ofFn (fun j => ((Vector.ofFn (fun k => vectorWord w (columnVector k))).get j).get i -
            (columnVector j).get i)) v = 0 ↔
        tetrahedralWord w (readColors v) i.val = v.get i := by
    simp only [dot, fixedRows_col_entry, ← readColors_get v]
    rw [← sumOver_map (List.finRange (n+1)) Fin.val
      (fun k => (tetrahedralMatrix w i.val k - (if i.val = k then 1 else 0)) * readColors v k),
      finRange_vals]
    exact (tetrahedralWord_fixed_iff_equation w (readColors v) i.val i.isLt).symm
  constructor
  · intro kernel
    refine ⟨(dot_base_row v).symm.trans (kernel _ List.mem_cons_self),?_⟩
    intro i
    exact (rowIff i).mp (kernel _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))))
  · rintro ⟨base,fixed⟩ r h
    rcases List.mem_cons.mp h with rfl | inRows
    · exact (dot_base_row v).trans base
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inRows
      exact (rowIff i).mpr (fixed i)

/-- Find a normalized tetrahedral certificate by elimination on the
matrix of the based fixed-color equations. -/
def solveTetrahedral (w : BraidWord n) : Option (Vector F4 (n+1)) :=
  (kernelVector (fixedRows w) (List.finRange (n+1))).map KernelVector.values

/-- Every result of elimination passes the independent coloring checker. -/
theorem solveTetrahedral_sound {w : BraidWord n} {v : Vector F4 (n+1)}
    (found : solveTetrahedral w = some v) : checkBasedTetrahedral w v.get = true := by
  have correct := kernelVector_correct (fixedRows w) (List.finRange (n+1)) (List.nodup_finRange (n+1))
  cases solution : kernelVector (fixedRows w) (List.finRange (n+1)) with
  | none => simp [solveTetrahedral, solution] at found
  | some witness =>
    have same : witness.values = v := by simpa [solveTetrahedral, solution] using found
    subst v
    rw [solution] at correct
    obtain ⟨kernel,_,one⟩ := correct
    obtain ⟨base,fixed⟩ := (fixedRows_iff w witness.values).mp kernel
    exact decide_eq_true ⟨base,⟨witness.free,one⟩,fixed⟩

/-- Elimination reports failure exactly when the based system has no
normalized solution. -/
theorem solveTetrahedral_none_iff (w : BraidWord n) :
    solveTetrahedral w = none ↔ ¬ HasBasedTetrahedralSolution w := by
  constructor
  · intro noSolution solution
    obtain ⟨v,accepted⟩ := (hasBasedTetrahedralSolution_iff_check w).mp solution
    have check := _root_.of_decide_eq_true accepted
    obtain ⟨base,⟨j,one⟩,fixed⟩ := check
    let values := Vector.ofFn v
    have get (i : Fin (n+1)) : values.get i = v i := by
      change (Vector.ofFn v)[i.val] = v i
      rw [Vector.getElem_ofFn]
    have reads : readColors values = fun k => if h : k < n+1 then v ⟨k,h⟩ else 0 := by
      funext k
      simp only [readColors, get]
    have kernel := (fixedRows_iff w values).mpr ⟨(get 0).trans base,fun i => by
      rw [reads, get]
      exact fixed i⟩
    have correct := kernelVector_correct (fixedRows w) (List.finRange (n+1)) (List.nodup_finRange (n+1))
    cases found : kernelVector (fixedRows w) (List.finRange (n+1)) with
    | none =>
      rw [found] at correct
      have zero := correct values kernel j (List.mem_finRange j)
      exact (by decide +kernel : (0 : F4) ≠ 1) (zero.symm.trans ((get j).trans one))
    | some witness => simp [solveTetrahedral, found] at noSolution
  · intro noSolution
    cases found : solveTetrahedral w with
    | none => rfl
    | some v => exact (noSolution ((hasBasedTetrahedralSolution_iff_check w).mpr
        ⟨v.get,solveTetrahedral_sound found⟩)).elim

/-- The solver finds a certificate exactly when the based system has a solution. -/
theorem solveTetrahedral_isSome_iff (w : BraidWord n) :
    (solveTetrahedral w).isSome = true ↔ HasBasedTetrahedralSolution w := by
  classical
  rw [Option.isSome_iff_ne_none]
  change (¬ solveTetrahedral w = none) ↔ HasBasedTetrahedralSolution w
  rw [solveTetrahedral_none_iff, not_not]

/-- A certificate found on a knot with unit Jones coefficients supplies
the counterexample in the challenge statement. -/
theorem counterexample_of_solvedTetrahedral {w : BraidWord n} (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    {v : Vector F4 (n+1)} (found : solveTetrahedral w = some v) :
    ∃ b : Braid, IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b :=
  counterexample_of_tetrahedralCertificate knot unit v.get (solveTetrahedral_sound found)

end Jones.TemperleyLiebZero.Tensor.FourSymbols
