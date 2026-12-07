import Proofs.GaussBraidCyclicTriangle

/-! Run with `lake env lean --run scripts/check-gauss-braid-triangles.lean`.
Check every forward triangle on knot braid words with at most four
strands and five crossings. A triangle is forward when a cyclic cut
makes all three strand passages go forward in the row order. Check the
width reduction and unknot conclusion in the remaining cyclic cases. -/

open Jones Jones.GaussReidemeister

private def words (gaps : Nat) : Nat → List (BraidWord gaps)
  | 0 => [[]]
  | length+1 => (List.finRange gaps).flatMap fun i =>
    [Sign.positive,.negative].flatMap fun sign =>
      (words gaps length).map (⟨i,sign⟩ :: ·)

private def rowArcs (labels : List Nat) (code : Array Event) (top bottom middle : Nat) :
    List (Nat × Nat) :=
  [top,bottom,middle].map fun k =>
    (labels.idxOf code[k]!.crossing,labels.idxOf code[(k+1)%code.size]!.crossing)

private def forwardThroughCut (length : Nat) (arcs : List (Nat × Nat)) : Bool :=
  arcs.any fun (cut,_) => arcs.all fun (u,v) =>
    (u+length-cut)%length < (v+length-cut)%length

private def directedCycle (arcs : List (Nat × Nat)) : Bool :=
  arcs.all fun (_,v) => arcs.any fun (u,_) => u == v

def main : IO Unit := do
  let mut total := 0
  let mut knots := 0
  let mut forwardCases := 0
  let mut otherCases := 0
  let mut cycles := 0
  for gaps in List.range 4 do
    for length in List.range 6 do
      for word in words gaps length do
        let braid : Braid := ⟨gaps,word⟩
        let labels := (List.range length).reverse.map fun i => 3*i+17
        total := total+1
        if let some read := (braidCode braid labels).attach then
          let code := read.val
          knots := knots+1
          let codeArray := code.toArray
          let begins := List.range code.length
          let over := begins.filter fun k => codeArray[k]!.over && codeArray[(k+1)%codeArray.size]!.over
          let under := begins.filter fun k => !codeArray[k]!.over && !codeArray[(k+1)%codeArray.size]!.over
          let mixed := begins.filter fun k => codeArray[k]!.over != codeArray[(k+1)%codeArray.size]!.over
          for i in over do
            for j in under do
              for k in mixed do
                if ((Move.triangle i j k).apply code).isSome then
                  let lifted := (replayBraidTriangle braid labels i j k).isSome
                  let arcs := rowArcs labels codeArray i j k
                  if forwardThroughCut labels.length arcs then
                    forwardCases := forwardCases+1
                    unless lifted do
                      let letters := word.map fun c => (c.index.val,c.sign == .positive)
                      throw (IO.userError s!"Forward triangle replay failed on {gaps+1} strands, word {letters}, positions {(i,j,k)}")
                  else
                    otherCases := otherCases+1
                    unless directedCycle arcs do
                      throw (IO.userError s!"Unclassified triangle at {(i,j,k)}")
                    unless (readCyclicTriangle code i j k).isSome do
                      throw (IO.userError s!"Cyclic triangle witness failed at {(i,j,k)}")
                    let some trim := replayBraidCyclicTriangleTrim braid labels i j k
                      | throw (IO.userError s!"Cyclic triangle trim failed at {(i,j,k)}")
                    if short : braid.word.length ≤ braid.gaps+2 then
                      have _unknotted := trim.isUnknot_of_excess_le_two (braidCode_isKnot read.property) short
                      cycles := cycles+1
                    else throw (IO.userError s!"Cyclic triangle exceeded the unknot check bound at {(i,j,k)}")
  IO.println s!"Matched all {forwardCases} forward triangles across {knots} knot braids among {total} words."
  IO.println s!"Trimmed and certified an unknot for all {cycles} cyclic triangles among the other {otherCases} cases."
