import Proofs.GaussBraidCurl

/-! Run with `lake env lean --run scripts/check-gauss-braid-curls.lean`.
Check the endpoint code after replaying every planar curl in knot words
with at most four strands and five crossings. -/

open Jones Jones.GaussReidemeister

private def words (gaps : Nat) : Nat → List (BraidWord gaps)
  | 0 => [[]]
  | length+1 => (List.finRange gaps).flatMap fun i =>
    [Sign.positive,.negative].flatMap fun sign =>
      (words gaps length).map (⟨i,sign⟩ :: ·)

def main : IO Unit := do
  let mut total := 0
  let mut knots := 0
  let mut curls := 0
  for gaps in List.range 4 do
    for length in List.range 6 do
      for word in words gaps length do
        let b : Braid := ⟨gaps,word⟩
        let labels := (List.range length).reverse.map fun i => 3*i+17
        total := total+1
        if let some code := braidCode b labels then
          knots := knots+1
          for label in labels do
            if ((Move.curl label).apply code).isSome then
              curls := curls+1
              unless (replayBraidCurl b labels label).isSome do
                let letters := word.map fun c => (c.index.val,c.sign == .positive)
                throw (IO.userError s!"Curl replay failed on {gaps+1} strands, word {letters}, label {label}")
  IO.println s!"Matched all {curls} curls across {knots} knot braids among {total} words."
