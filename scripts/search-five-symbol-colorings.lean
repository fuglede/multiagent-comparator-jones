import Proofs.MatchingJonesEvaluation
import Proofs.MatchingLaurentEvaluation
import Proofs.PermutationColoring

/-!
# Permutation coloring search on five-strand signed passes

Run with `lake env lean --run scripts/search-five-symbol-colorings.lean`.
Pass `--four-cycles 1` to test the four-cycle palette with first sign
mask 1. Each four-cycle run covers one first sign mask.
Every reported coloring is checked from its permutation and inverse tables.
-/

open Jones Jones.BraidColoring Jones.BoundaryMatchingTransfer

namespace FiveSymbolSignedPassSearch

private def pass (mask : Fin 16) : BraidWord 4 :=
  (List.finRange 4).map fun i => ⟨i, if mask.val.testBit i.val then .positive else .negative⟩

private def word (a b : Fin 16) : BraidWord 4 :=
  let flip (w : BraidWord 4) := w.map fun c => ⟨c.index, c.sign.flip⟩
  pass a ++ pass b ++ flip (pass a) ++ flip (pass b)

private def candidates : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun a => (List.finRange 16).filterMap fun b =>
    let w := word a b
    if a.val.testBit 0 && b.val.testBit 0 && unitAtTwo Strands5.model w &&
        matchingPolynomial Strands5.model w == [(0,1)] then some (a,b)
    else none

private def permutations [DecidableEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, values => values.flatMap fun head =>
    (permutations n (values.erase head)).map (head :: ·)

private def even : List (Fin 5) → Bool
  | [] => true
  | head :: tail => ((tail.countP fun j => j < head) % 2 == 0) == even tail

private def labelings (evenOnly : Bool) : List (Permutation 5) :=
  ((permutations 5 (List.finRange 5)).filter fun p => !evenOnly || even p).filterMap fun p =>
    Permutation.ofTables ⟨Vector.ofFn (fun j => p[j.val]?.getD 0),
      Vector.ofFn (fun j => Fin.ofNat 5 (p.idxOf j))⟩

private structure Palette where
  colors : Array (Permutation 5)
  positive : Array UInt32
  negative : Array UInt32
  stabilizer : List (Array Nat)

private def compile (images : Vector (Fin 5) 5) (evenOnly : Bool) : Option Palette := do
  let inverse := Vector.ofFn fun j => Fin.ofNat 5 (images.toList.idxOf j)
  let seed ← Permutation.ofTables ⟨images, inverse⟩
  let labels := labelings evenOnly
  let colors := ((labels.map (seed.over ·)).eraseDups).toArray
  let index (color : Permutation 5) := (colors.findIdx? (· == color)).getD colors.size
  let lookup (conjugate : Permutation 5 → Permutation 5 → Permutation 5) :=
    (colors.toList.flatMap fun x => colors.toList.map fun y => (index (conjugate x y)).toUInt32).toArray
  let over := lookup Permutation.over
  let undo := lookup Permutation.undo
  let stabilizer := labels.filterMap fun g =>
    if seed.over g == seed then some (colors.map fun color => index (color.over g)) else none
  if colors[0]? != some seed || colors.size > 32 ||
      !(over.all fun i => i.toNat < colors.size) || !(undo.all fun i => i.toNat < colors.size) ||
      !(stabilizer.all fun action => action.all (· < colors.size)) then none
  else
    let updatePairs (positive : Bool) := Array.ofFn fun pair : Fin 1024 =>
      let left := pair.val % 32
      let right := pair.val / 32
      if left < colors.size && right < colors.size then
        if positive then right.toUInt32 ||| (over[left*colors.size+right]! <<< 5)
        else undo[right*colors.size+left]! ||| (left.toUInt32 <<< 5)
      else 0
    some ⟨colors, updatePairs true, updatePairs false, stabilizer⟩

-- Keep the least next label among relabelings preserving the chosen prefix.
-- The first color is the seed at index zero. Each successive index uses five bits.
private def assignments (size : Nat) :
    Nat → UInt32 → UInt32 → List (Array Nat) → Array UInt32 → Array UInt32
  | 0, _, assignment, _, result => if assignment == 0 then result else result.push assignment
  | n+1, offset, assignment, stabilizer, result => Id.run do
    let mut result := result
    for i in [:size] do
      if stabilizer.all (fun action => i ≤ action[i]!) then
        let next := stabilizer.filter (fun action => i == action[i]!)
        result := assignments size n (offset+5) (assignment ||| (i.toUInt32 <<< offset)) next result
    return result

private structure CrossingTransfer where
  offset : UInt32
  clear : UInt32
  pairs : Array UInt32

private def step (assignment : UInt32) (crossing : CrossingTransfer) : UInt32 :=
  let pair := ((assignment >>> crossing.offset) &&& 1023).toNat
  let updated := crossing.pairs[pair]! <<< crossing.offset
  (assignment &&& crossing.clear) ||| updated

private def search (palette : Palette) (inputs : Array UInt32) (w : BraidWord 4) :
    Option (List (Permutation.Tables 5)) := Id.run do
  let crossings := w.map fun c =>
    let offset := c.index.val.toUInt32 * 5
    let pairs := if c.sign == .positive then palette.positive else palette.negative
    (⟨offset, ~~~((1023 : UInt32) <<< offset), pairs⟩ : CrossingTransfer)
  for input in inputs do
    if crossings.foldl step input == input then
      let tables := (List.range 5).filterMap fun j =>
        let i := ((input >>> (j.toUInt32*5)) &&& 31).toNat
        (palette.colors[i]?).map Permutation.toTables
      if Permutation.check ⟨4,w⟩ tables then return some tables
  return none

private def run (name : String) (seed : Vector (Fin 5) 5) (evenOnly : Bool)
    (cases : List (Fin 16 × Fin 16)) : IO Unit := do
  let some palette := compile seed evenOnly
    | throw (IO.userError s!"Invalid conjugation table for {name}")
  let inputs := assignments palette.colors.size 4 5 0 palette.stabilizer #[]
  let mut found := 0
  for (a,b) in cases do
    if let some tables := search palette inputs (word a b) then
      let values := tables.map fun t => (t.images.toList.map Fin.val, t.inverseImages.toList.map Fin.val)
      IO.println s!"{name} on masks ({a.val}, {b.val}): {repr values}"
      found := found + 1
  IO.println s!"{name}: {palette.colors.size} colors, {inputs.size} assignments per word, {found} of {cases.length} words colored"

private def runPalettes (fourCycleMask : Option (Fin 16)) : IO Unit := do
  let cases := candidates
  if let some mask := fourCycleMask then
    run "Four-cycles" #v[1,2,3,0,4] false (cases.filter fun (a,_) => a == mask)
  else
    run "Five-cycles under even relabelings" #v[1,2,3,4,0] true cases
    run "Transpositions" #v[1,0,2,3,4] false cases
    run "Two transpositions" #v[1,0,3,2,4] false cases
    run "Three-cycles" #v[1,2,0,3,4] false cases
    run "Three-cycle and transposition" #v[1,2,0,4,3] false cases

end FiveSymbolSignedPassSearch

def main (args : List String) : IO Unit :=
  match args with
  | [] => FiveSymbolSignedPassSearch.runPalettes none
  | ["--four-cycles", mask] => do
    let some value := mask.toNat?
      | throw (IO.userError "Expected an odd first sign mask from 1 to 15")
    if h : value < 16 ∧ value.testBit 0 = true then
      FiveSymbolSignedPassSearch.runPalettes (some ⟨value,h.1⟩)
    else throw (IO.userError "Expected an odd first sign mask from 1 to 15")
  | _ => throw (IO.userError "Expected no arguments or --four-cycles MASK")
