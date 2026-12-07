import Proofs.GaussBraidCyclicTriangleTrace
import Proofs.GaussBraidCyclicTriangleMinimalExample
import Proofs.JonesCoefficientSupport

/-! Run with `lake env lean --run scripts/check-outer-triple-trace.lean`.
Compare the counted cap trace to the smoothing graph, then verify every
coefficient in the reference support window for a short outer-triple word. -/

open Jones
open Jones.TemperleyLiebZero (Word capRows)
open Jones.TemperleyLiebLoop

private def capWords (gaps : Nat) : Nat → List (Word gaps)
  | 0 => [[]]
  | length+1 => (List.finRange gaps).flatMap fun i =>
    (capWords gaps length).map (i :: ·)

private def braidWords (gaps : Nat) : Nat → List (BraidWord gaps)
  | 0 => [[]]
  | length+1 => (List.finRange gaps).flatMap fun i =>
    [Sign.positive,.negative].flatMap fun sign =>
      (braidWords gaps length).map (⟨i,sign⟩ :: ·)

private def checkTriple (a b c : BraidWord n) (s t u : Sign) : IO Unit := do
  let braid : Braid := ⟨n+1,outerTripleBraidWord a b c s t u⟩
  let reference := ExactEvaluator.referencePolynomial braid
  let (lo,hi) := CoefficientSupport.exponentInterval braid
  for k in List.range (hi-lo+1).toNat do
    let e := lo+k
    unless outerTripleJones a b c s t u e == SparseLaurent.coefficient reference e do
      let letters := braid.word.map fun crossing => Int.ofNat (crossing.index.val+1) * crossing.sign.exponent
      throw (IO.userError s!"Outer-triple coefficient mismatch on {n+2} strands, word {letters}, exponent {e}")

def main : IO Unit := do
  let mut capCases := 0
  for gaps in List.range 5 do
    for length in List.range 6 do
      for word in capWords gaps length do
        unless closedCount gaps word == componentCount (capRows word) do
          throw (IO.userError s!"Closure count mismatch on {gaps+1} strands, caps {word.map Fin.val}")
        capCases := capCases+1
  IO.println s!"Matched the full closure count for {capCases} cap words."
  let mut braidCases := 0
  for gaps in List.range 3 do
    for aLength in List.range 3 do
      for bLength in List.range (3-aLength) do
        for cLength in List.range (3-aLength-bLength) do
          for a in braidWords gaps aLength do
            for b in braidWords gaps bLength do
              for c in braidWords gaps cLength do
                for s in [Sign.positive,.negative] do
                  for t in [Sign.positive,.negative] do
                    for u in [Sign.positive,.negative] do
                      checkTriple a b c s t u
                      braidCases := braidCases+1
  IO.println s!"Matched the coefficient window for {braidCases} signed outer triples."
  let exampleWord : BraidWord 1 := [⟨0,.positive⟩]
  checkTriple exampleWord (exampleWord ++ exampleWord) [] .positive .negative .positive
  let reference := ExactEvaluator.referencePolynomial GaussReidemeister.cyclicTriangleWidthExample
  for e in List.range 29 do
    let exponent := Int.ofNat e-26
    unless outerTripleJones exampleWord (exampleWord ++ exampleWord) [] .positive .negative .positive exponent ==
        SparseLaurent.coefficient reference exponent do
      throw (IO.userError s!"Cyclic triangle example mismatch at exponent {exponent}")
  IO.println "Matched the reflected outer triple of the six-crossing minimum-width example."
