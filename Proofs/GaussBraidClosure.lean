import Proofs.GaussReidemeisterReduction
import Proofs.ClosurePermutation

/-! Read the Gauss diagram of a one-component braid closure. -/

namespace Jones.GaussReidemeister

/-- Move the chosen event to the beginning of a cyclic Gauss code. -/
def startAt (event : Event) (g : Code) : Code :=
  let before := g.takeWhile (· != event)
  g.drop before.length ++ before

/-- Record the two crossing visits along the strands as they travel through
the braid and concatenate the visits in closure order. `labels` assigns IDs
to the crossings in the word. The result requires a single closure circuit. -/
def braidCode (b : Braid) (labels : List Nat) : Option Code := Id.run do
  let n := b.gaps+1
  if b.word.length != labels.length || labels.eraseDups.length != labels.length then return none
  let mut origins := (List.range n).toArray
  let mut events : Array Code := Array.replicate n []
  for (c,label) in b.word.zip labels do
    let i := c.index.val
    let left := origins[i]!
    let right := origins[i+1]!
    let positive := c.sign == .positive
    events := (events.set! left (⟨label,!positive,positive⟩ :: events[left]!)).set!
      right (⟨label,positive,positive⟩ :: events[right]!)
    origins := (origins.set! i right).set! (i+1) left
  let destinations := origins.toList.zipIdx.foldl (fun (a : Array Nat) (i,j) => a.set! i j) (Array.replicate n 0)
  let mut seen := []
  let mut current := 0
  for _ in [0:n] do
    if seen.contains current then return none
    seen := current::seen
    current := destinations[current]!
  if current != 0 then return none
  return some (seen.reverse.flatMap fun i => events[i]!.reverse)

/-- A word of nonzero signed one-based generator numbers. -/
def ofSignedWord (gaps : Nat) (w : List Int) : Option Braid := do
  let cs ← w.mapM fun i =>
    if h : i.natAbs-1 < gaps ∧ i ≠ 0 then
      some (⟨⟨i.natAbs-1,h.1⟩, if i < 0 then .negative else .positive⟩ : Crossing gaps)
    else none
  pure ⟨gaps,cs⟩

end Jones.GaussReidemeister
