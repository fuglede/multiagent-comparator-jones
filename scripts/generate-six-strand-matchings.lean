import Proofs.BoundaryMatchingTransfer

open Jones Jones.BoundaryMatchingTransfer Jones.ComponentFrontier

def pairings : Nat → List Nat → List (List (Nat × Nat))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel+1, a :: tail =>
    ((List.range tail.length).filter fun gap => gap % 2 == 0).flatMap fun gap =>
      match tail.drop gap with
      | [] => []
      | b :: rest =>
        (pairings fuel (tail.take gap)).flatMap fun inside =>
          (pairings fuel rest).map fun after => (a,b) :: (inside ++ after)

def toEndpoint (i : Nat) : Endpoint := if i < 6 then (false,i) else (true,11-i)

def encoded (pairs : List (Nat × Nat)) : Nat :=
  pairs.foldr (fun (a,b) rest => a + 16*b + 256*rest) 0

def asDiagram (pairs : List (Nat × Nat)) : Diagram :=
  pairs.map fun (a,b) => [toEndpoint a,toEndpoint b]

def emit (name : String) (values : Array Nat) (cols : Nat) : IO Unit := do
  IO.println s!"private def {name} : Array Nat := #["
  for i in [0:(values.size+cols-1)/cols] do
    let row := values.extract (cols*i) (cols*(i+1))
    let last := if cols*(i+1) < values.size then "," else "]"
    IO.println ("  " ++ String.intercalate ", " (row.toList.map toString) ++ last)

def main : IO Unit := do
  let pairs := (pairings 6 (List.range 12)).toArray
  if pairs.size != 132 then throw (IO.userError s!"Unexpected number of diagrams: {pairs.size}")
  let diagrams := pairs.map asDiagram
  let boundaries := diagrams.map (sortComponents ∘ boundary 2)
  let identity := diagrams.findIdx? fun d =>
    decide ((sortComponents (boundary 1 d)).Perm
      (sortComponents ((List.range 6).map fun i => [(0,i),(1,i)])))
  let some identity := identity | throw (IO.userError "Missing identity")
  let mut transitions := #[]
  for d in diagrams do
    for i in List.finRange 5 do
      let row := advance 5 1 i .capCup (boundary 1 d)
      let loops := row.count []
      let drawn := sortComponents (row.filter (!·.isEmpty))
      let some target := boundaries.findIdx? fun cs => decide (drawn.Perm cs)
        | throw (IO.userError s!"No target for {d}, {i.val}")
      if loops > 1 then throw (IO.userError "More than one loop in a row")
      transitions := transitions.push (target*2 + loops)
  IO.println s!"private def identityIndex : Fin 132 := {identity}\n"
  emit "pairCodes" (pairs.map encoded) 6
  IO.println ""
  emit "capTransitions" transitions 15
  IO.println ""
  emit "closureCounts" (diagrams.map fun d => ((closeEdges 5 1).foldl joinComponents (boundary 1 d)).length) 24
