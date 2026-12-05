import Proofs.KhovanovReduction

open Jones Jones.Khovanov.Reduction

private def stabilization (sign : Sign) : Braid := ⟨1, [⟨0, sign⟩]⟩
private def trefoil : Braid := ⟨1, List.replicate 3 ⟨0, .positive⟩⟩

def main : IO Unit := do
  let cases : List (String × Braid × List (Int × Int) × Nat) :=
    [("unknot", unknot, [(0, 0)], 0),
     ("positive stabilization", stabilization .positive, [(0, 0)], 1),
     ("negative stabilization", stabilization .negative, [(0, 0)], 1),
     ("positive trefoil", trefoil, [(0, 2), (2, 6), (3, 8)], 6)]
  for (name, braid, expected, pivots) in cases do
    let result := braidNormalForm braid
    let degrees := result.terminal.degreeTable
    unless degrees == expected && result.pivots == pivots do
      throw <| IO.userError s!"{name} gave degrees {degrees} and {result.pivots} pivots"
    IO.println s!"{name}  {degrees}  ({pivots} pivots)"
