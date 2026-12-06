import Proofs.EKTClaspFirstCut
import Proofs.EKTClaspUnitCandidate

/-!
Run with `lake env lean --run scripts/check-ekt-oriented-triples.lean`.
Supply a gap order such as `012` to check a different placement at the first cut.
-/

open Jones Jones.EKT

example : orientedClaspWrithe unitCandidateClaspWord (claspPairedDirections true true) = unitCandidateWrithe := by
  decide +kernel

example : orientedClaspWrithe claspWord (claspPairedDirections true true) = ll₂Writhe := by
  decide +kernel

private def orderName (order : ClaspGapOrder) : String :=
  let (i,j,k) := order
  s!"{i.val}{j.val}{k.val}"

def main (args : List String) : IO Unit := do
  let name ← match args with
    | [] => pure "210"
    | [name] => pure name
    | _ => throw (IO.userError "Supply one order of the gaps 0, 1, and 2")
  let some order := firstCutGapOrders.find? (fun o => orderName o == name)
    | throw (IO.userError s!"Unknown gap order {name}")
  let clasp := firstCutClasp order
  let some (left,right) := do
      let left ← clasp.orientedUnitTriples? (claspPairedDirections true true)
      let right ← clasp.orientedUnitTriples? (claspPairedDirections true false)
      some (left,right)
    | throw (IO.userError s!"A surviving affine system has fewer than three independent rows for {name}")
  let triples := (left ++ right).eraseDups
  unless triples == [firstCutCandidateTriple order] do
    throw (IO.userError s!"Unexpected list of net twist triples for {name}: {triples}")
  for (a,b,c) in triples do
    IO.println s!"Gap order {name} has unit Jones only at ({a}, {b}, {c})"
