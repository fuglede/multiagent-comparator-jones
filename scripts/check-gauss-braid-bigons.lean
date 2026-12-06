import Proofs.GaussBraidBigonWidth

/-! Run with `lake env lean --run scripts/check-gauss-braid-bigons.lean`.
Check parallel bigon endpoints on all knot braid words with at most four
strands and five crossings. Check the exchanged bigon and the one-strand
Markov reduction in every antiparallel case. -/

open Jones Jones.GaussReidemeister

private def words (gaps : Nat) : Nat → List (BraidWord gaps)
  | 0 => [[]]
  | length+1 => (List.finRange gaps).flatMap fun i =>
    [Sign.positive,.negative].flatMap fun sign =>
      (words gaps length).map (⟨i,sign⟩ :: ·)

def main : IO Unit := do
  let mut total := 0
  let mut knots := 0
  let mut parallel := 0
  let mut antiparallel := 0
  for gaps in List.range 4 do
    for length in List.range 6 do
      for word in words gaps length do
        let braid : Braid := ⟨gaps,word⟩
        let labels := (List.range length).reverse.map fun i => 3*i+17
        total := total+1
        if let some code := braidCode braid labels then
          knots := knots+1
          for first in labels do
            for second in labels do
              if ((Move.bigon first second).apply code).isSome then
                if bigonSameDirection code first second then
                  parallel := parallel+1
                  unless (replayBraidBigon braid labels first second).isSome do
                    let letters := word.map fun c => (c.index.val,c.sign == .positive)
                    throw (IO.userError s!"Parallel bigon replay failed on {gaps+1} strands, word {letters}, labels {first} {second}")
                else
                  antiparallel := antiparallel+1
                  unless (replayBraidBigonExchange braid labels first second).isSome do
                    let letters := word.map fun c => (c.index.val,c.sign == .positive)
                    throw (IO.userError s!"Antiparallel bigon exchange failed on {gaps+1} strands, word {letters}, labels {first} {second}")
                  unless (replayBraidAntiparallelBigonTrim braid labels first second).isSome do
                    let letters := word.map fun c => (c.index.val,c.sign == .positive)
                    throw (IO.userError s!"Antiparallel width reduction failed on {gaps+1} strands, word {letters}, labels {first} {second}")
  IO.println s!"Matched all {parallel} parallel bigons across {knots} knot braids among {total} words."
  IO.println s!"Matched the planar deletions on both sides of all {antiparallel} antiparallel exchanges."
  IO.println s!"Reduced the width and length by one in all {antiparallel} antiparallel cases."
