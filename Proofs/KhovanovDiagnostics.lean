import Statement
import Std.Data.HashMap

/-!
# Reduced Khovanov rank diagnostics over `𝔽₂`

This executable cube computation is intended for small braid diagrams. Each
coordinate of a differential column is represented by a bit.
-/

namespace Jones.Khovanov.Diagnostics

abbrev Degree := Int × Int

/-- The actual vertex sets used internally by the statement's component counter. -/
private def circleVertices (rows : List (Fin n × Routing)) : List (List Vertex) :=
  let columns := List.range (n + 1)
  let singletons := (List.range (rows.length + 1)).flatMap fun row =>
    columns.map fun col => [(row, col)]
  let edges := rows.zipIdx.flatMap fun ((i, routing), row) => rowEdges row i routing
  let closure := columns.map fun col => ((rows.length, col), (0, col))
  (edges ++ closure).foldl joinComponents singletons

example (rows : List (Fin n × Routing)) :
    (circleVertices rows).length = componentCount rows := rfl

private def smoothing (c : Crossing n) (one : Bool) : Fin n × Routing :=
  let vertical := match c.sign with
    | .positive => !one
    | .negative => one
  (c.index, if vertical then .vertical else .capCup)

private structure Resolution where
  circles : Array (List Vertex)
  /-- A label mask indicates precisely the circles labeled `X`. Its map value
  indexes the corresponding basis element in the whole cube. -/
  basis : Std.HashMap Nat Nat

private def labels (circleCount marked : Nat) : Array Nat := Id.run do
  let mut masks := #[0]
  for i in [:circleCount] do
    if i == marked then
      masks := masks.map (· ||| (1 <<< i))
    else
      masks := masks ++ masks.map (· ||| (1 <<< i))
  return masks

private structure Cube where
  states : Array Resolution
  degrees : Array Degree

private def makeCube (b : Braid) : Except String Cube := do
  let indexed := b.word.zipIdx
  let negatives := b.word.countP fun c => c.sign == .negative
  let writhe := (b.word.map fun c => c.sign.exponent).sum
  let mut states := #[]
  let mut degrees := #[]
  for state in [:(1 <<< b.word.length)] do
    let height := indexed.countP fun (_, i) => state.testBit i
    let i : Int := (height : Int) - negatives
    let rows := indexed.map fun (c, row) => smoothing c (state.testBit row)
    let circles := (circleVertices rows).toArray
    let some marked := circles.findIdx? (·.contains (0, 0))
      | throw "A resolution lacks the marked circle."
    let mut basis := {}
    for mask in labels circles.size marked do
      let xCount := ((List.range circles.size).filter mask.testBit).length
      let j : Int := i + writhe + circles.size + 1 - 2 * xCount
      basis := basis.insert mask degrees.size
      degrees := degrees.push (i, j)
    states := states.push ⟨circles, basis⟩
  return ⟨states, degrees⟩

private inductive Saddle where
  | merge (source₁ source₂ target : Nat)
  | split (source target₁ target₂ : Nat)

private structure SaddleMap where
  unchanged : List (Nat × Nat)
  saddle : Saddle

/-- Each circle of the finer resolution sits in a unique circle of the coarser
one. Exactly one coarse circle contains two fine circles. -/
private def coarsening (fine coarse : Resolution) :
    Except String (List (Nat × Nat) × Nat × Nat × Nat) := do
  let mut owners := Array.replicate coarse.circles.size ([] : List Nat)
  for i in [:fine.circles.size] do
    let some v := fine.circles[i]!.head? | throw "Empty resolution circle."
    let some j := coarse.circles.findIdx? (·.contains v)
      | throw "A circle has no coarse image."
    unless fine.circles[i]!.all coarse.circles[j]!.contains do
      throw "The two resolutions do not give a coarsening."
    owners := owners.modify j (i :: ·)
  let mut unchanged := []
  let mut double := none
  for j in [:owners.size] do
    match owners[j]! with
    | [i] => unchanged := (i, j) :: unchanged
    | [i, k] =>
      if double.isSome then throw "Two pairs of circles change at one saddle."
      double := some (i, k, j)
    | _ => throw "A coarse circle has a fiber of unexpected size."
  let some (i, k, j) := double | throw "The saddle changes no circle pair."
  return (unchanged, i, k, j)

private def makeSaddle (source target : Resolution) : Except String SaddleMap := do
  if source.circles.size == target.circles.size + 1 then
    let (unchanged, i, k, j) ← coarsening source target
    return ⟨unchanged, .merge i k j⟩
  else if target.circles.size == source.circles.size + 1 then
    let (unchanged, i, k, j) ← coarsening target source
    return ⟨unchanged.map Prod.swap, .split j i k⟩
  else
    throw "A cube edge neither joins nor splits a circle."

/-- Apply the Frobenius saddle over `𝔽₂[X]/(X²)`. The unchanged label
coordinates are renumbered to the target resolution. -/
private def applySaddle (edge : SaddleMap) (mask : Nat) : List Nat :=
  let kept := edge.unchanged.foldl (fun acc (i, j) =>
    if mask.testBit i then acc ||| (1 <<< j) else acc) 0
  match edge.saddle with
  | .merge a b j =>
    match mask.testBit a, mask.testBit b with
    | true, true => []
    | false, false => [kept]
    | _, _ => [kept ||| (1 <<< j)]
  | .split i a b =>
    let withA := kept ||| (1 <<< a)
    if mask.testBit i then [withA ||| (1 <<< b)] else [withA, kept ||| (1 <<< b)]

/-- Check the target grading and the marked label for every nonzero entry
while building the columns. -/
private def differential (cube : Cube) (crossings : Nat) :
    Except String (Array (Array Nat)) := do
  let mut columns := Array.replicate cube.degrees.size #[]
  for state in [:cube.states.size] do
    let some source := cube.states[state]? | throw "Missing source resolution."
    for crossing in [:crossings] do
      unless state.testBit crossing do
        let some target := cube.states[state ||| (1 <<< crossing)]?
          | throw "Missing target resolution."
        let saddle ← makeSaddle source target
        for (mask, sourceId) in source.basis.toList do
          for image in applySaddle saddle mask do
            let some targetId := target.basis[image]?
              | throw "The saddle did not preserve the marked X label."
            let (i, j) := cube.degrees[sourceId]!
            unless cube.degrees[targetId]! == (i + 1, j) do
              throw "The differential does not have bidegree (1,0)."
            columns := columns.modify sourceId (·.push targetId)
  return columns

private def columnBits (column : Array Nat) : Nat :=
  column.foldl (fun bits index => bits ^^^ (1 <<< index)) 0

private def homologyRanks (degrees : Array Degree) (columns : Array (Array Nat)) :
    Except String (List (Degree × Nat)) := do
  let bits := columns.map columnBits
  for column in columns do
    unless column.foldl (fun sum i => sum ^^^ bits[i]!) 0 == 0 do
      throw "The computed differential does not square to zero."
  let mut chain : Std.HashMap Degree Nat := {}
  let mut outgoing : Std.HashMap Degree Nat := {}
  let mut pivots := Array.replicate columns.size 0
  for i in [:degrees.size] do
    let degree := degrees[i]!
    chain := chain.insert degree (chain.getD degree 0 + 1)
    let mut col := bits[i]!
    while col != 0 do
      let pivot := col.log2
      let previous := pivots[pivot]!
      if previous == 0 then
        pivots := pivots.set! pivot col
        outgoing := outgoing.insert degree (outgoing.getD degree 0 + 1)
        break
      col := col ^^^ previous
  let mut ranks := []
  for (degree, dim) in chain.toList do
    let (i, j) := degree
    let boundaries := outgoing.getD (i - 1, j) 0 + outgoing.getD degree 0
    if dim < boundaries then throw "The boundary ranks exceed the chain dimension."
    if boundaries < dim then ranks := (degree, dim - boundaries) :: ranks
  return ranks.mergeSort fun ((i, j), _) ((i', j'), _) =>
    j < j' || (j == j' && i ≤ i')

private def writhe (b : Braid) : Int := (b.word.map fun c => c.sign.exponent).sum

private def bracketTerms (b : Braid) : List (Nat × Int) :=
  (bracketStates b.word).map fun (rows, exponent) => (componentCount rows - 1, exponent)

private def preparedJones (w : Int) (terms : List (Nat × Int)) (e : Int) : Int :=
  let sign : Int := if w % 2 = 0 then 1 else -1
  sign * (terms.map fun (loops, exponent) =>
    loopPowerCoefficient loops (e + 3 * w - exponent)).sum

/-- The state terms can be prepared once while comparing all coefficients. -/
theorem jonesCoefficient_prepared (b : Braid) (e : Int) :
    jonesCoefficient b e = preparedJones (writhe b) (bracketTerms b) e := by
  simp only [preparedJones, writhe, bracketTerms, List.map_map, jonesCoefficient]
  rfl

private def termRadius (w : Int) (term : Nat × Int) : Nat :=
  (term.2 - 3 * w).natAbs + 2 * term.1

private def bracketRadius (w : Int) (terms : List (Nat × Int)) : Nat :=
  ((terms.map (termRadius w)).max?).getD 0

private theorem loopPower_outside (m : Nat) (e : Int)
    (h : e < -2 * m ∨ 2 * (m : Int) < e) :
    loopPowerCoefficient m e = 0 := by
  induction m generalizing e with
  | zero =>
    have hne : e ≠ 0 := by omega
    simp [loopPowerCoefficient, oneCoefficient, hne]
  | succ m ih =>
    rw [loopPowerCoefficient, ih (e - 2) (by omega), ih (e + 2) (by omega)]
    rfl

private theorem sum_map_zero (terms : List α) (f : α → Int)
    (h : ∀ term ∈ terms, f term = 0) : (terms.map f).sum = 0 := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rw [List.map_cons, List.sum_cons, h term (by simp), ih]
    · rfl
    · intro other ho
      exact h other (List.mem_cons_of_mem term ho)

/-- This window contains all powers in the normalized bracket, independently
of any homology calculation. -/
theorem jonesCoefficient_outside (b : Braid) (e : Int)
    (h : bracketRadius (writhe b) (bracketTerms b) < e.natAbs) :
    jonesCoefficient b e = 0 := by
  rw [jonesCoefficient_prepared]
  unfold preparedJones
  rw [sum_map_zero, Int.mul_zero]
  intro term ht
  have hr : termRadius (writhe b) term ≤ bracketRadius (writhe b) (bracketTerms b) :=
    List.le_max?_getD_of_mem (List.mem_map.mpr ⟨term, ht, rfl⟩)
  rcases term with ⟨loops, exponent⟩
  unfold termRadius at hr
  apply loopPower_outside
  omega

structure Report where
  chainRank : Nat
  ranks : List (Degree × Nat)
  /-- Quantum degree, even-degree rank, odd-degree rank. -/
  columns : List (Int × Nat × Nat)
  jones : List (Int × Int)
  deriving Repr

private def parityColumns (ranks : List (Degree × Nat)) : List (Int × Nat × Nat) := Id.run do
  let mut totals : Std.HashMap Int (Nat × Nat) := {}
  for ((i, j), rank) in ranks do
    let (even, odd) := totals.getD j (0, 0)
    totals := totals.insert j (if i % 2 == 0 then (even + rank, odd) else (even, odd + rank))
  return totals.toList.mergeSort (fun a b => a.1 ≤ b.1)

/-- Compute and cross-check a small closed braid. Every exponent in either
support window is compared, including zero coefficients. -/
def compute (b : Braid) : Except String Report := do
  unless componentCount (b.word.map fun c => (c.index, .crossed)) == 1 do
    throw "The braid must close to a knot."
  let cube ← makeCube b
  let ranks ← homologyRanks cube.degrees (← differential cube b.word.length)
  let columns := parityColumns ranks
  let terms := bracketTerms b
  let w := writhe b
  let bracketBound := bracketRadius w terms
  let bound := columns.foldl (fun bound (j, _, _) => max bound (2 * j.natAbs)) bracketBound
  let mut jones := []
  for i in [:2 * bound + 1] do
    let e : Int := (i : Int) - bound
    let j := -(e / 2)
    let (_, even, odd) := (columns.find? fun entry => entry.1 == j).getD (j, 0, 0)
    let sign : Int := if j % 2 == 0 then 1 else -1
    let expected := if e % 2 == 0 then sign * ((even : Int) - odd) else 0
    let actual := preparedJones w terms e
    unless expected == actual do
      throw s!"Jones coefficient mismatch at A^{e}: {expected} versus {actual}."
    if actual != 0 then jones := (e, actual) :: jones
  return ⟨cube.degrees.size, ranks, columns, jones.reverse⟩

end Jones.Khovanov.Diagnostics
