import Proofs.FiveStrandBurau

/-!
# The five-dimensional Temperley–Lieb action on five strands

One checked monomial map per cap generator suffices to advance rows of
the five-dimensional block. The ordinary braid word action then needs one
row update per crossing.
-/

namespace Jones.TL₅

open Lean.Grind

private def diagramMonomial (m : State) (j : Fin 5) : Option (Nat × Nat) :=
  (block1[m.val]!)[j.val]!

private def capMonomial (i : Fin 4) (j : Fin 5) : Option (Nat × Fin 5) :=
  let step := capStep model.identity i
  (diagramMonomial step.2 j).bind fun (a,k) =>
    if h : k < 5 then some (step.1+a, ⟨k,h⟩) else none

/-- The monomial exponent and destination basis vector of a cap. -/
def oneThroughCapData (i : Fin 4) (j : Fin 5) : Nat × Fin 5 :=
  (capMonomial i j).getD (0,0)

private theorem capMonomial_total (i : Fin 4) (j : Fin 5) :
    capMonomial i j = some (oneThroughCapData i j) := by
  rcases fin_four i with rfl | rfl | rfl | rfl <;>
    (have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
     rcases choices with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private def composedMonomial (m : State) (i : Fin 4) (j : Fin 5) : Option (Nat × Nat) :=
  (capMonomial i j).bind fun (a,k) =>
    (diagramMonomial m k).map fun (b,r) => (a+b,r)

private def appendedMonomial (m : State) (i : Fin 4) (j : Fin 5) : Option (Nat × Nat) :=
  let step := capStep m i
  (diagramMonomial step.2 j).map fun (b,r) => (step.1+b,r)

private theorem monomialCompatibility_checked :
    (List.finRange 42).all (fun m => (List.finRange 4).all fun i =>
      (List.finRange 5).all fun j => composedMonomial m i j == appendedMonomial m i j) = true := by
  decide +kernel

private theorem monomialCompatibility (m : State) (i : Fin 4) (j : Fin 5) :
    composedMonomial m i j = appendedMonomial m i j := by
  have hm := List.all_eq_true.mp monomialCompatibility_checked m (List.mem_finRange m)
  have hi := List.all_eq_true.mp hm i (List.mem_finRange i)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi j (List.mem_finRange j))

variable {K : Type} [CommRing K]

private def monomialValue (d : K) (r : Nat) : Option (Nat × Nat) → K
  | none => 0
  | some (a,k) => if k = r then d^a else 0

private theorem entry_eq_monomialValue (d : K) (m : State) (r : Nat) (j : Fin 5) :
    entry block1 d m r j.val = monomialValue d r (diagramMonomial m j) := by
  unfold entry diagramMonomial
  cases (block1[m.val]!)[j.val]! <;> rfl

private def capRow (d : K) (i : Fin 4) (u : Fin 5 → K) (j : Fin 5) : K :=
  match capMonomial i j with
  | none => 0
  | some (a,k) => d^a*u k

private theorem value_composedMonomial (d : K) (m : State) (i : Fin 4) (r : Nat) (j : Fin 5) :
    monomialValue d r (composedMonomial m i j) =
      capRow d i (fun k => entry block1 d m r k.val) j := by
  unfold composedMonomial capRow
  cases h : capMonomial i j with
  | none => rfl
  | some t =>
    obtain ⟨a,k⟩ := t
    simp only [Option.bind_some, entry_eq_monomialValue]
    change monomialValue d r ((diagramMonomial m k).map fun (b,l) => (a+b,l)) =
      d^a*monomialValue d r (diagramMonomial m k)
    cases dmon : diagramMonomial m k with
    | none => simp [monomialValue, Semiring.mul_zero]
    | some term =>
      obtain ⟨b,l⟩ := term
      by_cases eq : l = r <;> simp [monomialValue, eq, Semiring.pow_add, Semiring.mul_zero]

private theorem value_appendedMonomial (d : K) (m : State) (i : Fin 4) (r : Nat) (j : Fin 5) :
    monomialValue d r (appendedMonomial m i j) =
      d^(capStep m i).1*entry block1 d (capStep m i).2 r j.val := by
  rw [entry_eq_monomialValue]
  unfold appendedMonomial
  change monomialValue d r ((diagramMonomial (capStep m i).2 j).map
      fun (b,l) => ((capStep m i).1+b,l)) =
    d^(capStep m i).1*monomialValue d r (diagramMonomial (capStep m i).2 j)
  cases dmon : diagramMonomial (capStep m i).2 j with
  | none => simp [monomialValue, Semiring.mul_zero]
  | some term =>
    obtain ⟨b,l⟩ := term
    by_cases eq : l = r <;> simp [monomialValue, eq, Semiring.pow_add, Semiring.mul_zero]

private theorem cap_row_entries (d : K) (m : State) (i : Fin 4) (r : Nat) (j : Fin 5) :
    capRow d i (fun k => entry block1 d m r k.val) j =
      d^(capStep m i).1*entry block1 d (capStep m i).2 r j.val := by
  rw [← value_composedMonomial, monomialCompatibility, value_appendedMonomial]

omit [CommRing K] in
private theorem rowLookup (f : Fin 5 → K) (j : Fin 5) [Inhabited K] :
    (Array.ofFn f)[j.val]! = f j := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem cap_row_add_scaled (d s : K) (i : Fin 4) (u v : Fin 5 → K) (j : Fin 5) :
    capRow d i (fun k => u k+s*v k) j = capRow d i u j+s*capRow d i v j := by
  unfold capRow
  cases capMonomial i j with
  | none => grind
  | some t => obtain ⟨a,k⟩ := t; grind

/-- Multiply a row of the five-dimensional block by one braid generator. -/
def block1RowAdvance [Inhabited K] (d : K) (weight : Sign → K)
    (u : Array K) (c : Crossing 4) : Array K :=
  Array.ofFn fun j : Fin 5 =>
    u[j.val]!+weight c.sign*capRow d c.index (fun k => u[k.val]!) j

/-- The entrywise row update in terms of the cap monomial. -/
theorem block1RowAdvance_entry [Inhabited K] (d : K) (weight : Sign → K)
    (u : Array K) (c : Crossing 4) (j : Fin 5) :
    (block1RowAdvance d weight u c)[j.val]! =
      u[j.val]!+weight c.sign*d^(oneThroughCapData c.index j).1*u[(oneThroughCapData c.index j).2.val]! := by
  simp only [block1RowAdvance, rowLookup, capRow, capMonomial_total, Semiring.mul_assoc]

private theorem block1RowAdvance_add_scaled [Inhabited K] (d s : K) (weight : Sign → K)
    (c : Crossing 4) (u v z : Array K)
    (relation : ∀ j : Fin 5, z[j.val]! = u[j.val]!+s*v[j.val]!) (j : Fin 5) :
    (block1RowAdvance d weight z c)[j.val]! =
      (block1RowAdvance d weight u c)[j.val]!+s*(block1RowAdvance d weight v c)[j.val]! := by
  have vector : (fun k : Fin 5 => z[k.val]!) =
      fun k : Fin 5 => u[k.val]!+s*v[k.val]! := funext relation
  simp only [block1RowAdvance, rowLookup, relation j, vector, cap_row_add_scaled]
  grind

/-- Advance a row through a braid word using the five-dimensional action. -/
def block1ApplyRow [Inhabited K] (d : K) (weight : Sign → K)
    (u : Array K) (w : BraidWord 4) : Array K :=
  w.foldl (block1RowAdvance d weight) u

private theorem block1ApplyRow_add_scaled [Inhabited K] (d s : K) (weight : Sign → K)
    (w : BraidWord 4) (u v z : Array K)
    (relation : ∀ j : Fin 5, z[j.val]! = u[j.val]!+s*v[j.val]!) (j : Fin 5) :
    (block1ApplyRow d weight z w)[j.val]! =
      (block1ApplyRow d weight u w)[j.val]!+s*(block1ApplyRow d weight v w)[j.val]! := by
  induction w generalizing u v z with
  | nil => exact relation j
  | cons c w ih =>
    exact ih _ _ _ (block1RowAdvance_add_scaled d s weight c u v z relation)

private def diagramRow (d : K) (m : State) (r : Nat) : Array K :=
  Array.ofFn fun j : Fin 5 => entry block1 d m r j.val

private theorem block1RowAdvance_diagram [Inhabited K] (d : K) (weight : Sign → K)
    (m : State) (r : Nat) (c : Crossing 4) (j : Fin 5) :
    (block1RowAdvance d weight (diagramRow d m r) c)[j.val]! =
      (diagramRow d m r)[j.val]!+
        (weight c.sign*d^(capStep m c.index).1)*(diagramRow d (capStep m c.index).2 r)[j.val]! := by
  simp only [block1RowAdvance, diagramRow, rowLookup, cap_row_entries]
  grind

private theorem block1ApplyRow_diagram [Inhabited K] (d : K) (weight : Sign → K) (m : State)
    (w : BraidWord 4) (r : Nat) (j : Fin 5) :
    (block1ApplyRow d weight (diagramRow d m r) w)[j.val]! =
      matrix block1 d weight m w r j.val := by
  induction w generalizing m with
  | nil => simp only [block1ApplyRow, List.foldl_nil, diagramRow, rowLookup, matrix]
  | cons c w ih =>
    change (block1ApplyRow d weight (block1RowAdvance d weight (diagramRow d m r) c) w)[j.val]! = _
    rw [block1ApplyRow_add_scaled d (weight c.sign*d^(capStep m c.index).1) weight w
      (diagramRow d m r) (diagramRow d (capStep m c.index).2 r) _
      (block1RowAdvance_diagram d weight m r c), ih, ih, matrix]

/-- The matrix of a braid word on the five-dimensional block, by rows. -/
def block1WordMatrix [Inhabited K] (d : K) (weight : Sign → K) (w : BraidWord 4) : Array (Array K) :=
  Array.ofFn fun r : Fin 5 => block1ApplyRow d weight (diagramRow d model.identity r.val) w

/-- The computed block matrix agrees with each checked diagram-block entry. -/
theorem block1WordMatrix_row [Inhabited K] (d : K) (weight : Sign → K)
    (w : BraidWord 4) (r j : Fin 5) :
    ((block1WordMatrix d weight w)[r.val]!)[j.val]! =
      matrix block1 d weight model.identity w r.val j.val := by
  rw [block1WordMatrix, rowLookup, block1ApplyRow_diagram]

private theorem rowFold_zero [Inhabited K] (d : K) (weight : Sign → K)
    (w : BraidWord 4) (u : Array K) (zero : ∀ j : Fin 5, u[j.val]! = 0) (j : Fin 5) :
    (block1ApplyRow d weight u w)[j.val]! = 0 := by
  induction w generalizing u with
  | nil => exact zero j
  | cons c w ih =>
    apply ih
    intro k
    simp only [block1RowAdvance, rowLookup, zero, capRow]
    split <;> grind

private def combineRows [Inhabited K] (rows : Fin 5 → Array K) (coeff : Fin 5 → K)
    (is : List (Fin 5)) : Array K :=
  Array.ofFn fun j : Fin 5 => (is.map fun i => coeff i*(rows i)[j.val]!).sum

private theorem combineRows_cons [Inhabited K] (rows : Fin 5 → Array K) (coeff : Fin 5 → K)
    (i j : Fin 5) (is : List (Fin 5)) :
    (combineRows rows coeff (i :: is))[j.val]! =
      (combineRows rows coeff is)[j.val]!+coeff i*(rows i)[j.val]! := by
  simp only [combineRows, rowLookup, List.map_cons, List.sum_cons]
  grind

private theorem applyRow_combine [Inhabited K] (d : K) (weight : Sign → K) (w : BraidWord 4)
    (rows : Fin 5 → Array K) (coeff : Fin 5 → K) (is : List (Fin 5)) (j : Fin 5) :
    (block1ApplyRow d weight (combineRows rows coeff is) w)[j.val]! =
      (combineRows (fun i => block1ApplyRow d weight (rows i) w) coeff is)[j.val]! := by
  induction is with
  | nil =>
    have zero (rs : Fin 5 → Array K) (k : Fin 5) :
        (combineRows rs coeff [])[k.val]! = 0 := by
      simp only [combineRows, rowLookup, List.map_nil, List.sum_nil]
    rw [rowFold_zero d weight w _ (zero rows), zero]
  | cons i is ih =>
    rw [block1ApplyRow_add_scaled d (coeff i) weight w
      (combineRows rows coeff is) (rows i) _
      (fun j => combineRows_cons rows coeff i j is), combineRows_cons, ih]

private theorem diagramRow_identity [Inhabited K] (d : K) (i j : Fin 5) :
    (diagramRow d model.identity i.val)[j.val]! = if j = i then 1 else 0 := by
  have data : block1[model.identity.val]! =
      #[some (0,0),some (0,1),some (0,2),some (0,3),some (0,4)] := by decide +kernel
  have diagonal (k : Fin 5) :
      (#[some (0,0),some (0,1),some (0,2),some (0,3),some (0,4)] :
        Array (Option (Nat × Nat)))[k.val]! = some (0,k.val) := by
    have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  rw [diagramRow, rowLookup, entry, data, diagonal]
  simp [Semiring.pow_zero, Fin.ext_iff]

/-- A row of the word matrix is the word action on the corresponding basis row. -/
theorem block1WordMatrix_basisRow [Inhabited K] (d : K) (weight : Sign → K)
    (w : BraidWord 4) (i j : Fin 5) :
    ((block1WordMatrix d weight w)[i.val]!)[j.val]! =
      (block1ApplyRow d weight (Array.ofFn fun k : Fin 5 => if k=i then 1 else 0) w)[j.val]! := by
  let row : Array K := Array.ofFn fun k : Fin 5 => if k=i then 1 else 0
  simp only [block1WordMatrix, rowLookup]
  change (block1ApplyRow d weight (diagramRow d model.identity i.val) w)[j.val]! =
    (block1ApplyRow d weight row w)[j.val]!
  have start (k : Fin 5) : (diagramRow d model.identity i.val)[k.val]! =
      row[k.val]!+(0 : K)*row[k.val]! := by
    simp only [diagramRow_identity, Semiring.zero_mul, AddCommMonoid.add_zero, row, rowLookup]
  rw [block1ApplyRow_add_scaled d 0 weight w row row _ start,
    Semiring.zero_mul, AddCommMonoid.add_zero]

private theorem combineRows_basis [Inhabited K] (d : K) (u : Array K) (j : Fin 5) :
    (combineRows (fun i => diagramRow d model.identity i.val) (fun i => u[i.val]!)
      (List.finRange 5))[j.val]! = u[j.val]! := by
  have finRange : List.finRange 5 = [0,1,2,3,4] := by decide +kernel
  simp only [combineRows, rowLookup, finRange, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, diagramRow_identity]
  have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl <;> simp <;> grind

private theorem applyRow_mul_entries [Inhabited K] (d : K) (weight : Sign → K)
    (w : BraidWord 4) (u : Array K) (j : Fin 5) :
    (block1ApplyRow d weight u w)[j.val]! =
      ((List.finRange 5).map fun i => u[i.val]! *
        ((block1WordMatrix d weight w)[i.val]!)[j.val]!).sum := by
  let rows : Fin 5 → Array K := fun i => diagramRow d model.identity i.val
  let v := combineRows rows (fun i => u[i.val]!) (List.finRange 5)
  have relation (i : Fin 5) : u[i.val]! = v[i.val]!+(0 : K)*v[i.val]! := by
    simp only [v, rows, combineRows_basis, Semiring.zero_mul, AddCommMonoid.add_zero]
  rw [block1ApplyRow_add_scaled d 0 weight w v v u relation]
  simp only [Semiring.zero_mul, AddCommMonoid.add_zero]
  change (block1ApplyRow d weight (combineRows rows (fun i => u[i.val]!) (List.finRange 5)) w)[j.val]! = _
  rw [applyRow_combine, combineRows, rowLookup]
  simp only [rows, block1WordMatrix, rowLookup]

/-- Entrywise multiplication formula for consecutive braid words. -/
theorem block1WordMatrix_append [Inhabited K] (d : K) (weight : Sign → K)
    (u v : BraidWord 4) (i j : Fin 5) :
    ((block1WordMatrix d weight (u ++ v))[i.val]!)[j.val]! =
      ((List.finRange 5).map fun k =>
        ((block1WordMatrix d weight u)[i.val]!)[k.val]! *
        ((block1WordMatrix d weight v)[k.val]!)[j.val]!).sum := by
  simp only [block1WordMatrix, rowLookup]
  change ((u ++ v).foldl (block1RowAdvance d weight) (diagramRow d model.identity i.val))[j.val]! = _
  rw [List.foldl_append]
  exact applyRow_mul_entries d weight v _ j

/-- The trace of the direct row product equals the transfer trace. -/
theorem block1WordMatrix_trace [Inhabited K] (d : K) (weight : Sign → K) (w : BraidWord 4) :
    ((List.finRange 5).map fun j => ((block1WordMatrix d weight w)[j.val]!)[j.val]!).sum =
      trace block1 5 d weight model.identity w := by
  unfold trace
  simp only [block1WordMatrix_row]
  have range : (List.finRange 5).map Fin.val = List.range 5 := by decide +kernel
  rw [← range, List.map_map]
  rfl

/-- Compute the five-dimensional trace using one forward update per row
and crossing. -/
def fastFiveBlockTrace (a : Rat) (w : BraidWord 4) : Rat :=
  let mat := block1WordMatrix (loopValue a) (cupWeight a) w
  ((List.finRange 5).map fun j => (mat[j.val]!)[j.val]!).sum

/-- The direct matrix evaluator agrees with the trace in the Jones formula. -/
theorem fastFiveBlockTrace_eq (a : Rat) (w : BraidWord 4) :
    fastFiveBlockTrace a w = fiveBlockTrace a w :=
  block1WordMatrix_trace (loopValue a) (cupWeight a) w

end Jones.TL₅
