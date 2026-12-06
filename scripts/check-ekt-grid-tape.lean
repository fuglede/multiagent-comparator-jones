import Proofs.BraidMarkovTape
import Proofs.EKTClaspGridPrefix
import Proofs.EKTClaspGridTail

open Jones

private def parseWord : List Int → Option Braid
  | n :: rest =>
    if n < 0 then none else (BraidMarkovTape.word n.toNat rest).map (fun w => ⟨n.toNat,w⟩)
  | [] => none

private def same (a b : Braid) : Bool :=
  if h : a.gaps = b.gaps then decide ((h ▸ a.word) = b.word) else false

/-- Read the unpacked grid tape from standard input. -/
def main : IO Unit := do
  let input ← IO.getStdin
  let data ← input.readToEnd
  let mut count := 0
  let mut block := 0
  let mut current := EKT.unitCandidateAfterGridRow
  let mut expected := current
  for raw in data.splitOn "\n" do
    match raw.splitOn " " with
    | [] | [""] => pure ()
    | tag :: fields =>
      let some nums := fields.mapM String.toInt? | throw (IO.userError s!"bad record {tag}")
      if tag == "grid" then
        if !same current expected then throw (IO.userError s!"checkpoint {block} disagrees with location {nums}")
        block := block + 1
      else if tag == "source" then
        let some source := parseWord nums | throw (IO.userError "bad source")
        if !same current source then throw (IO.userError s!"source {block} disagrees")
      else if tag == "target" then
        let some target := parseWord nums | throw (IO.userError "bad target")
        expected := target
      else if tag == "edit" then
        let some edit := BraidMarkovTape.decode nums | throw (IO.userError s!"bad edit at {block} {count}")
        let some next := BraidMarkovTape.replayWords current [edit] |
          throw (IO.userError s!"replay failed at block {block}, edit {count}, prefix {nums.take 8}")
        current := next
        count := count + 1
      else throw (IO.userError s!"bad tag {tag}")
  if !same current expected then throw (IO.userError "last checkpoint disagrees")
  if !same current EKT.gridBeforeTailBraid then throw (IO.userError "end differs from the checked tail")
  IO.println s!"Checked {count} edits across {block} checkpoints. End has {current.gaps+1} strands and {current.word.length} crossings."
