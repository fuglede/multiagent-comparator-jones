import Proofs.FiveStrandSignedPass
import Proofs.MatchingJonesEvaluation
import Proofs.MatchingLaurentEvaluation

/-! Run with `lake env lean --run scripts/search-five-strand-four-passes.lean`. -/

open Jones Jones.BoundaryMatchingTransfer

namespace FourPassSearch

private abbrev Half := Fin 256

private def masks (n : Half) : Fin 16 × Fin 16 :=
  (Fin.ofNat 16 (n.val / 16), Fin.ofNat 16 n.val)

private def halfWord (n : Half) : BraidWord 4 :=
  let (a,b) := masks n
  FiveStrandSignedPass.pass a ++ FiveStrandSignedPass.pass b

private def maskList (u v : Half) : List Nat :=
  let (a,b) := masks u
  let (c,d) := masks v
  [a.val,b.val,c.val,d.val]

private def positiveCounts (u v : Half) : List Nat :=
  (List.range 4).map fun i => (maskList u v).countP (fun n => n.testBit i)

private def rotate (x : List Nat) : List Nat := x.drop 1 ++ x.take 1

private def mirror (x : List Nat) : List Nat := x.map (15-·)

private def reverseMask (x : Nat) : Nat :=
  (List.range 4).foldl (fun u i => 2*u+(x.testBit i).toNat) 0

private def reflect (x : List Nat) : List Nat := x.reverse.map reverseMask

private def rotations (x : List Nat) : List (List Nat) := [x,rotate x,rotate (rotate x),rotate (rotate (rotate x))]

private def maskKey (x : List Nat) : Nat := x.foldl (fun u n => 16*u+n) 0

private def representative (u v : Half) : Bool :=
  let x := maskList u v
  let orbit := rotations x ++ rotations (mirror x) ++ rotations (reflect x) ++ rotations (mirror (reflect x))
  orbit.all fun y => maskKey x ≤ maskKey y

private def halves : List Half := List.finRange 256

private def survivors : List (Half × Half) := Id.run do
  let left := halves.map fun n => (n,prefixAtTwo Strands5.model (halfWord n))
  let right := halves.map fun n => (n,suffixAtTwo Strands5.model (halfWord n))
  let mut result := []
  for (u,p) in left do
    for (v,q) in right do
      if unitAtTwoFromHalves 4 p q then result := (u,v) :: result
  return result.reverse

private def exactUnit (u v : Half) : Bool :=
  matchingPolynomial Strands5.model (halfWord u ++ halfWord v) == [(0,1)]

private def balanced (u v : Half) : Bool := (positiveCounts u v).all (· == 2)

def run : IO Unit := do
  let passed := survivors
  let halfWords := halves.map halfWord
  let packed := packedUnitAtTwoPairs Strands5.model halfWords halfWords
  let agrees := packed == passed.map fun (u,v) => (halfWord u,halfWord v)
  IO.println s!"Signings tested: {halves.length * halves.length}"
  IO.println s!"Unit evaluation at A=2: {passed.length}"
  IO.println s!"Balanced signings passing at A=2: {passed.countP (fun (u,v) => balanced u v)}"
  IO.println s!"Packed and exact split screens agree: {agrees}"
  let reps := passed.filter fun (u,v) => representative u v
  IO.println s!"Symmetry representatives passing at A=2: {reps.length}"
  IO.println s!"Representatives with unit Laurent polynomial: {reps.countP (fun (u,v) => exactUnit u v)}"

end FourPassSearch

def main : IO Unit := FourPassSearch.run
