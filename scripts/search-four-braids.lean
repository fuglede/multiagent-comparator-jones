import Proofs.FourBraidSearch
import Proofs.BraidReductionCertificate

/-!
Run with `lake env lean --run scripts/search-four-braids.lean`.
The default run compares both exact searches through length three and
retains all candidates from a pruned run through length five.
-/

open Jones FourBraidSearch

private def signedWord (b : Braid) : List Int :=
  b.word.map fun c => c.sign.exponent * ((c.index.val : Int) + 1)

private def certificate (word : Word) : Option (BraidReduction.Certificate (closedBraid word)) :=
  BraidReduction.certify (word.length + 2) 2 (closedBraid word)

private def reportCandidate (word : Word) : String :=
  let b := closedBraid word
  let input := s!"{signedWord b}"
  match certificate word with
  | none => s!"{input} unresolved"
  | some proof =>
    let trace := proof.trace.map fun next => (next.gaps + 1, signedWord next)
    s!"{input} -> {trace}"

def main (args : List String) : IO UInt32 := do
  let bound ← match args with
    | [] => pure 5
    | [arg] =>
      match arg.toNat? with
      | some n => pure n
      | none => throw (IO.userError "The bound must be a nonnegative integer.")
    | _ => throw (IO.userError "Usage: search-four-braids.lean [bound]")
  let comparisonBound := min bound 3
  let baseline := unpruned comparisonBound
  let comparison := pruned comparisonBound
  unless baseline.length == comparison.length &&
      baseline.all (comparison.contains ·) && comparison.all (baseline.contains ·) do
    throw (IO.userError "The pruned and unpruned candidate lists disagree.")
  IO.println s!"Comparison through length {comparisonBound}: {baseline.length} candidates in both runs."
  let all := wordsThrough bound
  let knotWords := all.countP isKnotClosure
  let candidates := pruned bound
  let certified := candidates.countP fun word => (certificate word).isSome
  IO.println s!"Four strands through length {bound}: {all.length} words, {knotWords} knot closures."
  IO.println s!"Unit Jones: {candidates.length}. Certified unknots: {certified}. Unresolved: {candidates.length - certified}."
  IO.println "Candidate words with traces as (number of strands, signed word):"
  candidates.forM fun word => IO.println (reportCandidate word)
  return 0
