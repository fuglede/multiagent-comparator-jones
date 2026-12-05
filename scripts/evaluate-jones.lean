import Proofs.ExactJonesEvaluator

open Jones Jones.ExactEvaluator Jones.SparseLaurent

private def parseCrossing (gaps : Nat) (token : String) : Except String (Crossing gaps) := do
  let some i := token.toInt? | throw s!"Invalid crossing: {token}"
  if h : i.natAbs > 0 ∧ i.natAbs - 1 < gaps then
    return ⟨⟨i.natAbs - 1, h.2⟩, if i > 0 then .positive else .negative⟩
  else
    throw s!"Crossing {i} must have absolute value between 1 and {gaps}"

private def parseBraid (args : List String) : Except String Braid := do
  let strands :: tokens := args | throw "Missing strand count"
  let some (gaps + 1) := strands.toNat? | throw "The strand count must be a positive integer"
  let word ← tokens.mapM (parseCrossing gaps)
  return ⟨gaps, word⟩

private def alphabet (gaps : Nat) : List (Crossing gaps) :=
  (List.finRange gaps).flatMap fun i => [⟨i, .positive⟩, ⟨i, .negative⟩]

private def words (gaps : Nat) : Nat → List (BraidWord gaps)
  | 0 => [[]]
  | length + 1 => (alphabet gaps).flatMap fun c => (words gaps length).map (c :: ·)

private def checkWord (strands : Nat) (word : List Int) (expected : Polynomial) : IO Unit := do
  let b ← IO.ofExcept (parseBraid (toString strands :: word.map toString))
  let p := fastPolynomial b
  let q := referencePolynomial b
  unless p == expected && q == expected do
    throw (IO.userError s!"Fixture failed for {strands} strands, {word}: fast {p}, reference {q}")

private def selfCheck : IO Unit := do
  checkWord 1 [] [(0, 1)]
  checkWord 2 [] [(-2, -1), (2, -1)]
  checkWord 2 [1] [(0, 1)]
  checkWord 2 [-1] [(0, 1)]
  checkWord 3 [1, 2] [(0, 1)]
  checkWord 3 [1, -2] [(0, 1)]
  checkWord 2 [1, 1] [(-10, -1), (-2, -1)]
  checkWord 2 [-1, -1] [(2, -1), (10, -1)]
  checkWord 2 [1, 1, 1] [(-16, -1), (-12, 1), (-4, 1)]
  checkWord 2 [-1, -1, -1] [(4, 1), (12, 1), (16, -1)]
  checkWord 3 [1, -2, 1, -2] [(-8, 1), (-4, -1), (0, 1), (4, -1), (8, 1)]
  checkWord 3 [1] [(-2, -1), (2, -1)]
  checkWord 3 [1, 2, -2, -1] [(-4, 1), (0, 2), (4, 1)]
  let mut count := 0
  for gaps in List.range 4 do
    for length in List.range 4 do
      for word in words gaps length do
        let b : Braid := ⟨gaps, word⟩
        unless fastPolynomial b == referencePolynomial b do
          let letters := word.map fun c => c.sign.exponent * (Int.ofNat c.index.val + 1)
          throw (IO.userError s!"Mismatch on {gaps+1} strands, word {letters}")
        count := count + 1
  IO.println s!"Matched 13 fixtures and all {count} words of length at most 3 on 1–4 strands."

private def evaluate (args : List String) : IO Unit := do
  let (verify, args) := match args with
    | "--verify" :: braid => (true, braid)
    | braid => (false, braid)
  let b ← IO.ofExcept (parseBraid args)
  let result := fastPolynomial b
  if verify && result != referencePolynomial b then
    throw (IO.userError "The transfer polynomial differs from the reference state sum")
  IO.println s!"{result}"

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println "Usage: lake env lean --run scripts/evaluate-jones.lean [--verify] STRANDS [SIGNED-GENERATOR ...]"
    IO.println "       lake env lean --run scripts/evaluate-jones.lean --self-check"
    IO.println "Output is a list of (A exponent, coefficient) pairs, with t = A^(-4)."
    return 0
  try
    if args == ["--self-check"] then selfCheck else evaluate args
    return 0
  catch err =>
    IO.eprintln err.toString
    return 1
