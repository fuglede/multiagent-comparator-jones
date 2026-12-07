import Proofs.FiveStrandSixPassMoment
import Proofs.FiveStrandSixPassSample
import Proofs.MatchingLaurentEvaluation

/-! Run with `lake env lean --run scripts/search-five-strand-six-pass-sample.lean`. -/

namespace Jones.FiveStrandSixPass.Sample

open BoundaryMatchingTransfer
open SparseLaurent

private def sampleMasks : List SignMask := Id.run do
  let mut state : UInt64 := 1
  let mut masks := #[]
  for _ in [:4096] do
    state := 6364136223846793005 * state + 1
    masks := masks.push (Fin.ofNat 16777216 (state.toNat >>> 32))
  return masks.toList.eraseDups

private def exactUnit (p : Polynomial) : Bool := (p.filter fun term => term.2 != 0) == [(0,1)]

def run : IO Unit := do
  let rows := pairFlags
  let secondMoment := sampleMasks.filter fun mask => oppositePairCount rows ((signedWord mask).map Crossing.sign) == 70
  let integerScreen := secondMoment.filter fun mask => unitAtTwo Strands5.model (signedWord mask)
  let measurements := secondMoment.map fun mask =>
    let word := signedWord mask
    (mask, matchingPolynomial Strands5.model word, matchingMoments Strands5.model word)
  let exact := measurements.filterMap fun (mask,p,_) => if exactUnit p then some mask else none
  let higherMomentScreen := measurements.filterMap fun (mask,_,moments) =>
    if moments = MomentsAtOne.single 0 1 then some mask else none
  let momentsMatch := higherMomentScreen.isPerm exact
  let momentsAgree := measurements.all fun (_,p,moments) => decide (moments = MomentsAtOne.ofPolynomial p)
  let replaysMatch := exact.isPerm replayedMasks
  let rejected := secondMoment.filter fun mask => !integerScreen.contains mask
  let rejectionsMatch := rejected.isPerm rejectedMasks
  let rejectedMoments := measurements.filterMap fun (mask,_,moments) =>
    if rejected.contains mask then some moments else none
  let zeroThird := rejectedMoments.filter fun moments => moments.third == 0
  let nonzeroFourth := zeroThird.countP (fun moments => moments.fourth != 0)
  IO.println s!"Distinct signings tested: {sampleMasks.length}"
  IO.println s!"Signings with zero second Jones moment: {secondMoment.length}"
  IO.println s!"Signings with unit evaluation at bracket parameter two: {integerScreen.length}"
  IO.println s!"Signings with unit moments through order four: {higherMomentScreen.length}"
  IO.println s!"Signings with unit Laurent polynomial: {exact.length}"
  IO.println s!"Unit signings outside the opposite-pass family: {exact.countP fun mask => !hasOppositeHalves mask}"
  IO.println s!"The moment transfer agrees with the Laurent evaluator: {momentsAgree}"
  IO.println s!"The higher moment test and exact Laurent test accept the same signings: {momentsMatch}"
  IO.println s!"The exact survivor list agrees with the checked replay list: {replaysMatch}"
  IO.println s!"The integer rejection list agrees with the checked exclusion list: {rejectionsMatch}"
  IO.println s!"Rejected signings with nonzero third moment: {rejected.length - zeroThird.length}"
  IO.println s!"Rejected signings with zero third and nonzero fourth moment: {nonzeroFourth}"
  unless replaysMatch && rejectionsMatch && momentsAgree && momentsMatch do
    throw (IO.userError "The sample results disagree")

end Jones.FiveStrandSixPass.Sample

def main : IO Unit := Jones.FiveStrandSixPass.Sample.run
