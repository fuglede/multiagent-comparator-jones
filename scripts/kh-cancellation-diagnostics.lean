import Proofs.KhovanovDiagnostics

open Jones Jones.Khovanov.Diagnostics

private def signedWord (gaps : Nat) (letters : List Int) : IO Braid := do
  let word ← letters.mapM fun letter => do
    let index := letter.natAbs - 1
    if h : letter != 0 && index < gaps then
      have valid : index < gaps := by
        simpa using (Bool.and_eq_true_iff.mp h).2
      return (⟨⟨index, valid⟩, if letter > 0 then .positive else .negative⟩ : Crossing gaps)
    else
      throw <| IO.userError s!"Invalid braid letter {letter} on {gaps + 1} strands."
  return ⟨gaps, word⟩

private def run (name : String) (gaps : Nat) (letters : List Int) : IO Report := do
  let b ← signedWord gaps letters
  let report ← IO.ofExcept (compute b)
  IO.println s!"{name}, {gaps + 1} strands, word {letters}"
  IO.println s!"  reduced chain rank: {report.chainRank}"
  IO.println s!"  ((i, j), rank): {repr report.ranks}"
  IO.println s!"  (j, even rank, odd rank): {repr report.columns}"
  IO.println s!"  (A exponent, coefficient): {repr report.jones}"
  return report

def main : IO Unit := do
  let unknot ← run "unknot" 0 []
  unless unknot.ranks == [((0, 0), 1)] && unknot.jones == [(0, 1)] do
    throw <| IO.userError "Unexpected unknot normalization."
  let trefoil ← run "positive trefoil" 1 [1, 1, 1]
  unless trefoil.ranks == [((0, 2), 1), ((2, 6), 1), ((3, 8), 1)] do
    throw <| IO.userError "Unexpected positive trefoil gradings."
  let thin ← run "mirror of positive 5_1" 1 [-1, -1, -1, -1, -1]
  let thick ← run "10_132 in Knot Atlas convention" 3 [1, 1, 1, -2, -1, -1, -2, -3, 2, -3, -3]
  unless thin.jones == thick.jones do
    throw <| IO.userError "The designated same-Jones pair has different coefficients."
  let expectedJones : List (Int × Int) := [(8, 1), (16, 1), (20, -1), (24, 1), (28, -1)]
  unless thick.jones == expectedJones do
    throw <| IO.userError "The same-Jones pair disagrees with the tabulated polynomial."
  let rank := fun (report : Report) => (report.ranks.map Prod.snd).sum
  unless rank thin == 5 && rank thick == 11 do
    throw <| IO.userError "Unexpected reduced ranks for the designated pair."
  let cancellations := thick.columns.filter fun (_, even, odd) => even > 0 && odd > 0
  unless cancellations == [(-8, 2, 1), (-6, 1, 1), (-2, 1, 1)] do
    throw <| IO.userError "Unexpected opposite-parity cancellation columns."
