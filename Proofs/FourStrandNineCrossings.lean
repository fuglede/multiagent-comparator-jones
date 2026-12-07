import Proofs.FourStrandNineCover
import Proofs.FourStrandIntegerTrace
import Proofs.FourStrandSevenCrossings
import Proofs.BraidReductionReplay
import Proofs.LeftDestabilization

/-! Four-strand Jones detection through nine crossings by an integer
trace test and checked Markov reductions. -/

namespace Jones.FourStrandNine

open BraidReduction CoxeterBraid

private def target (w : Word) : Bool :=
  w.length ≤ 7 || (List.finRange 3).any (fun i => (w.map Crossing.index).count i == 1)

private def firstPositive : Word → Bool
  | [] => true
  | c :: _ => c.sign = .positive

private def surviving (root : Indices) : List Word :=
  (signed root).filter fun w => firstPositive w && TL₄.unitAtTwo w

-- Share recipes across signings that shorten by exactly the same edits.
private def recipes : Array (List (Edit 3)) := #[
  [.cycle 5,.braid 0 0 1],
  [.cycle 6,.braid 0 0 0],
  [.cycle 7,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 3,.braid 0 0 0,.cycle 8,.braid 0 0 0,.cycle 8,.braid 0 0 0],
  [.cycle 7,.exposeCycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 4,.braid 0 0 0,.cycle 4,.braid 0 0 3,.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.cycle 4,.braid 0 0 2],
  [.cycle 3,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 8,.braid 0 0 3],
  [.cycle 4,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 8,.braid 0 0 3,.cycle 8,.braid 0 0 0],
  [.cycle 4,.braid 0 0 0],
  [.cycle 7,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 8,.braid 0 0 3,.cycle 1,.braid 0 0 3],
  [.cycle 5,.braid 0 0 1,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 3,.braid 0 0 0,.cycle 4,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 2,.braid 0 0 0,.cycle 8,.braid 0 0 0],
  [.cycle 8,.insert 1 .positive,.cycle 3,.cycle 5,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1,.cycle 5,.cancel 0 0],
  [.cycle 5,.braid 0 0 0],
  [.cycle 8,.cancel 0 0],
  [.cycle 5,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 2,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.insert 0 .negative,.cycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.exposeCycle 1,.braid 0 0 2,.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.cycle 6,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 7,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 7,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 7,.exposeCycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 4,.braid 0 0 1],
  [.cycle 3,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 1,.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.cycle 6,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 3,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.cycle 8,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.insert 0 .negative,.cycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 1,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 7,.braid 0 0 0,.cycle 5,.braid 0 0 0,.cycle 3,.exposeCycle 1,.braid 0 0 3,.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.insert 0 .negative,.cycle 1,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 1,.cycle 5,.cancel 0 0],
  [.cycle 5,.braid 0 0 1,.cycle 8,.braid 0 0 0],
  [.cycle 2,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 8,.braid 0 0 2],
  [.cycle 2,.exposeCycle 1,.braid 0 0 0,.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.cycle 4,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 1],
  [.cycle 8,.braid 0 0 2,.cycle 8,.braid 0 0 0],
  [.cycle 3,.braid 0 0 1],
  [.cycle 5,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 3,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 3,.braid 0 0 1,.cycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 5,.braid 0 0 0,.cycle 6,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 3,.braid 0 0 0],
  [.cycle 6,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 3,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 7,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 3,.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 8,.braid 0 0 2,.cycle 1,.braid 0 0 2],
  [.cycle 7,.braid 0 0 0,.cycle 2,.cancel 0 2],
  [.cycle 4,.braid 0 0 1,.cycle 8,.braid 0 0 0],
  [.cycle 4,.braid 0 0 1,.cycle 2,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 6,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0],
  [.cycle 4,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.cycle 1,.braid 0 0 0],
  [.cycle 6,.insert 2 .positive,.cycle 5,.cycle 2,.braid 0 0 0,.cycle 5,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1,.cycle 5,.cancel 0 0],
  [.cycle 4,.braid 0 0 0,.cycle 5,.braid 0 0 0,.cycle 3,.exposeCycle 1,.braid 0 0 3,.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.cycle 2,.braid 0 0 0,.cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 3,.insert 1 .negative,.cycle 8,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1,.cycle 5,.cancel 0 0],
  [.cycle 6,.braid 0 0 0,.cycle 8,.braid 0 0 0],
  [.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 1,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 2],
  [.cycle 5,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 1],
  [.cycle 3,.exposeCycle 1,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 2,.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.cycle 4,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 4,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.braid 0 0 0,.cycle 3,.exposeCycle 1,.braid 0 0 3,.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 2,.cycle 1,.braid 0 0 2],
  [.cycle 5,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.braid 0 0 0,.cycle 7,.cancel 0 1],
  [.cycle 4,.exposeCycle 1,.braid 0 0 0,.cycle 7,.braid 0 0 0,.cycle 8,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 2],
  [.cycle 7,.exposeCycle 1,.braid 0 0 0],
  [.braid 0 0 0,.cycle 5,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.cycle 3,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 7,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 1],
  [.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.cycle 3,.braid 0 0 0,.cycle 8,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 2],
  [.braid 0 0 0,.cycle 6,.cancel 0 2],
  [.cycle 2,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 2,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 1],
  [.cycle 4,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 1],
  [.braid 0 0 0,.cycle 8,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 2],
  [.cycle 6,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.cycle 7,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.braid 0 0 0,.cycle 3,.braid 0 0 1,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.braid 0 0 0,.cycle 5,.cancel 0 3],
  [.cycle 6,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0],
  [.cycle 2,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 5,.braid 0 0 1,.cycle 8,.braid 0 0 0,.cycle 8,.braid 0 0 0],
  [.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 1],
  [.cycle 2,.braid 0 0 1,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.cycle 4,.exposeCycle 1,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.cycle 2,.braid 0 0 1,.cycle 5,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 1,.exposeCycle 1,.braid 0 0 0],
  [.cycle 7,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.cycle 2,.braid 0 0 1,.cycle 2,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.cycle 2,.braid 0 0 1,.cycle 7,.braid 0 0 0,.cycle 8,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 2],
  [.cycle 2,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 8,.braid 0 0 1,.cycle 8,.braid 0 0 0],
  [.cycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0]
]

private abbrev Entry := Indices × List Nat

-- Each row gives the unsigned index word and one recipe number for every
-- surviving signing, in the order used by `surviving`.
private def batches : List (List Entry) := [
  [
    ([1,0,0,0,0,0,2,1,2],[]),
    ([1,0,0,0,0,2,1,0,2],[0]),
    ([1,0,0,0,1,0,2,1,2],[1,1,1,2,1,1,3,1,1]),
    ([1,0,0,0,1,0,2,2,2],[]),
    ([1,0,0,0,1,1,2,1,2],[])
  ],
  [
    ([1,0,0,0,1,1,2,2,2],[]),
    ([1,0,0,0,1,2,1,0,2],[0,0,0,0,0,4,0,0,5]),
    ([1,0,0,0,1,2,1,2,1],[]),
    ([1,0,0,0,1,2,1,2,2],[]),
    ([1,0,0,0,1,2,2,1,2],[])
  ],
  [
    ([1,0,0,0,1,2,2,2,1],[]),
    ([1,0,0,0,2,1,0,0,2],[6,6,6,6,6,6,6,6]),
    ([1,0,0,0,2,1,0,1,2],[7,7,7,8,7,7,7,7,7]),
    ([1,0,0,0,2,1,0,2,2],[9,9,10,9,10]),
    ([1,0,0,0,2,1,1,1,2],[])
  ],
  [
    ([1,0,0,0,2,1,1,2,2],[]),
    ([1,0,0,0,2,1,2,1,0],[11,11,11,11,12,11,11,11,12]),
    ([1,0,0,0,2,1,2,1,1],[]),
    ([1,0,0,0,2,1,2,2,1],[]),
    ([1,0,0,0,2,1,2,2,2],[])
  ],
  [
    ([1,0,0,0,2,2,1,0,2],[13,13,13,14,14]),
    ([1,0,0,0,2,2,1,1,2],[]),
    ([1,0,0,0,2,2,1,2,1],[]),
    ([1,0,0,0,2,2,2,1,0],[]),
    ([1,0,0,0,2,2,2,1,1],[])
  ],
  [
    ([1,0,0,0,2,2,2,1,2],[]),
    ([1,0,0,1,0,1,2,1,2],[15,1,1,15,15,1,1,15,15,15,16,15,15,15,1,1,15,15,15,15,1,1,15,15,15,17,18,15,15,1,1,15,15,15,15,1,1,15,15]),
    ([1,0,0,1,0,1,2,2,2],[]),
    ([1,0,0,1,0,2,1,2,1],[19,19,19,17,19,19,19,19,17,19,19,19,19,19,19,19,19,19,19,19,19,20,20,19,19,19,19,19,19,19,19,20,20,19,19,19,19,19,19]),
    ([1,0,0,1,0,2,1,2,2],[21,22,23,21,21,21,21,21,21,17,23,21,21])
  ],
  [
    ([1,0,0,1,0,2,2,1,2],[17,24,24,24,24,25,24,24,17,17,17,24,24]),
    ([1,0,0,1,0,2,2,2,1],[]),
    ([1,0,0,1,1,0,2,1,2],[1,1,26,1,1,1,1,1,1,1,1]),
    ([1,0,0,1,1,0,2,2,2],[]),
    ([1,0,0,1,1,2,1,0,2],[0,0,0,27,27,0,0,0,0,0,0,0,0,0,0])
  ],
  [
    ([1,0,0,1,2,1,0,2,1],[28,28,28,28,28,28,28,28,29,28,28,28,28,28,20,28,28,28,28,28,20,28,28,28,28,20,28,28,28,28,28,20,28,28,28]),
    ([1,0,0,1,2,1,0,2,2],[9,30,9,9,31,9,9,9,31,9,9,9,29]),
    ([1,0,0,1,2,1,2,1,0],[11,11,11,32,11,11,11,11,32,11,11,11,11,11,11,11,11,32,11,11,11,11,32,11,11,11,11,11,33,11,11,11,11,11,11,34,11,11,11]),
    ([1,0,0,1,2,2,1,0,2],[27,27,27,27,14,27,27,27,27,27,35,35,36]),
    ([1,0,0,1,2,2,2,1,0],[])
  ],
  [
    ([1,0,0,2,1,0,1,0,2],[37,37,38,37,37,38,38,38,37,37,37,38,38,37,38,37,37,37,37,37,37,37,37,38,38,38,37,37,37,37,38,38,38,37,37,37,37]),
    ([1,0,0,2,1,0,1,1,2],[37,37,37,38,37,38,37,37,37,37,37,37,37,37,37]),
    ([1,0,0,2,1,0,1,2,2],[37,37,39,40,39,37,37,37,41,39,37,37,37]),
    ([1,0,0,2,1,0,2,1,0],[42,42,42,43,42,42,42,42,42,42,42,42,42,43,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,12,42,42,43,42]),
    ([1,0,0,2,1,0,2,1,1],[39,42,42,42,42,20,42,42,20,42,42,42,42])
  ],
  [
    ([1,0,0,2,1,0,2,2,1],[44,39,44,39,20,44,20,44,44,20,44,20]),
    ([1,0,0,2,1,0,2,2,2],[45,39,45,45,39]),
    ([1,0,0,2,1,1,0,1,2],[38,38,38,38,38,38,38,38,38,46,38]),
    ([1,0,0,2,1,1,0,2,2],[30,30,41,41]),
    ([1,0,0,2,1,1,1,0,2],[27])
  ],
  [
    ([1,0,0,2,1,2,1,0,1],[47,47,47,47,47,47,47,47,47,48,47,47,20,47,47,47,47,47,47,47,47,20,47,47,20,47,47,47,47,47,47,47,47,20,47]),
    ([1,0,0,2,1,2,1,1,0],[47,32,47,47,47,47,47,47,32,47,47,47,47,47,47]),
    ([1,0,0,2,1,2,2,1,0],[32,49,49,32,49,49,49,49,49,49,50,49,12]),
    ([1,0,0,2,2,1,0,1,2],[51,51,52,51,52,52,51,52,51,51,53,51,51]),
    ([1,0,0,2,2,1,0,2,1],[54,55,56,55,20,20,20,20,20,20,20,20])
  ],
  [
    ([1,0,0,2,2,1,1,0,2],[52,52,27,27]),
    ([1,0,0,2,2,1,2,1,0],[57,57,32,32,57,57,32,57,32,57,57,12,57]),
    ([1,0,0,2,2,2,1,0,1],[]),
    ([1,0,0,2,2,2,1,0,2],[27,58,14,27,27]),
    ([1,0,0,2,2,2,1,1,0],[])
  ],
  [
    ([1,0,1,0,1,1,2,1,2],[59,1,59,59,59,59,59,59,59,59,59,1,59,59,59,59,59,59,59,59,1,59,59,59,59,59,59,1,59,59,59,59,59,59,59,59,59,59,1,59,59,1,59,59,59,59,59]),
    ([1,0,1,0,1,1,2,2,2],[]),
    ([1,0,1,0,1,2,1,2,1],[59,59,59,19,59,59,59,59,59,59,59,59,59,59,59,19,59,59,59,59,59,59,19,59,59,59,59,59,59,59,19,59,59,59,59,59,19,59,59,59,59,59,59,59,59,19,59,59,59,19,59,59,59,59,59,19,59,59,59,59,59,59,59,59,19,59,59,59,59,59,59,59,19,59,59,59,59,59,59,59,59,19,59,59,19,59,59,59,59,59,59,59,59,19,59,59,59,59,59,59,59,19,59,59,59,59,59,59,59,59,19,59,59,59,59,59,19,59,59]),
    ([1,0,1,0,1,2,1,2,2],[59,59,59,59,59,59,60,59,59,21,59,59,59,59,59,21,59,59,59,59,59,59,59,59,21,59,61,59,59,59,59,59,59,59,59,59,21,59,59]),
    ([1,0,1,0,1,2,2,1,2],[59,59,24,59,59,59,59,59,59,59,59,24,59,62,59,59,59,59,59,59,59,59,59,59,63,59,59,64,59,59,59,59,59,59,59,59,24,59,59])
  ],
  [
    ([1,0,1,0,1,2,2,2,1],[]),
    ([1,0,1,0,2,1,0,1,2],[65,7,65,65,65,66,67,67,65,65,65,67,67,65,65,66,67,67,65,65,65,7,68,65,7,7,7,65,65,65,65,65,65,65,7,7,65,7,7,7,65,65,65,7,65,65,7,7,7,65,7,65,65,65,68,67,67,65,65,65,65,67,67,65,65,68,67,67,65,65,65,65,7,7,7,7,65,65,65,7,65,65,65,67,65,7,7,7,65,65,65,7,7,7,65,7,7,7,65,7,7,65]),
    ([1,0,1,0,2,1,0,2,1],[65,65,65,65,65,65,28,28,65,65,65,28,28,65,65,65,65,69,65,65,65,65,65,28,28,65,65,28,28,65,65,65,65,28,65,28,28,65,28,65,65,20,20,65,28,28,65,28,65,65,28,28,65,65,28,28,28,28,65,65,20,65,20,28,28,28,28,65,65,28,28,65,28,65,65,20,20,65,28,28,65,28,65,65,28,28,28,65,28,28,28,28,65,65,20,20,65,28,28,28,28,65,65,28,65]),
    ([1,0,1,0,2,1,1,1,2],[59,59,59,59,59]),
    ([1,0,1,0,2,1,1,2,2],[59,59,59,59,59,59,59,59,59,59,70])
  ],
  [
    ([1,0,1,0,2,1,2,1,1],[59,59,59,59,59,59,11,59,59,59,59,59,11,59,59,59,59,59,59,59,59,11,59,59,59,59,59,59,11,59,59,59,59,59,11,59,59,59,59,59,59,59,59,59,11,59,59]),
    ([1,0,1,0,2,1,2,2,1],[59,59,59,71,59,59,59,59,59,59,59,59,59,71,59,59,59,59,59,59,20,59,71,59,59,59,59,59,59,59,59,71,59,20,59,59,59,59,59]),
    ([1,0,1,0,2,1,2,2,2],[59,59,59,59,59,72,59,73,59]),
    ([1,0,1,0,2,2,1,1,2],[59,59,59,59,59,59,59,59,74,59,59]),
    ([1,0,1,0,2,2,1,2,1],[59,75,59,59,59,59,59,59,59,59,59,59,59,75,59,59,59,59,59,59,20,59,20,59,59,59,59,59,59,59,59,20,59,20,59,59,59,59,59])
  ],
  [
    ([1,0,1,0,2,2,2,1,1],[]),
    ([1,0,1,0,2,2,2,1,2],[59,59,59,59,24,59,24,59,59]),
    ([1,0,1,0,2,2,2,2,2],[]),
    ([1,0,1,1,0,2,1,0,2],[0,0,0,0,0,76,0,0,0,0,0,0,76,0,0,0,0,0,0,77,0,0,0,0,0,0,0,78,0,0,0,0,0]),
    ([1,0,1,1,1,0,2,1,2],[1,1,1,1,1])
  ],
  [
    ([1,0,1,1,1,0,2,2,2],[]),
    ([1,0,1,1,1,2,1,0,2],[0,0,0,0,0,0,0,79,0,0,0]),
    ([1,0,1,1,2,1,0,1,2],[80,80,81,81,81,81,81,80,80,80,82,82,81,80,80,80,80,80,80,83,68,84,83,68,80,80,80,80,82,83,82,80,80,80,80,80]),
    ([1,0,1,1,2,1,0,2,2],[9,31,9,9,9,9,9,9,9,85,9,9,9,9,9]),
    ([1,0,1,1,2,2,1,0,2],[79,79,79,79,79,79,79,79,79,79,79,79,36,79,36])
  ],
  [
    ([1,0,1,2,1,0,1,2,1],[86,86,86,86,86,87,87,87,88,88,87,87,87,87,87,87,89,89,90,89,89,87,87,91,87,88,88,86,87,87,87,87,87,87,87,87,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,87,87,20,87,87,20,20,20,20,20,87,87,20,87,87,87,20,87,87,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,87,20,87,87,87,20,20,20,87,20,87,87,20,87,87,87,87]),
    ([1,0,1,2,1,0,2,1,1],[42,42,42,42,42,42,42,42,42,42,20,42,42,42,42,42,42,42,42,42,20,42,42,42,42,42,42,20,42,42,42,42,42,42,42,20,20,42,42,42,42]),
    ([1,0,1,2,1,0,2,1,2],[92,92,92,92,92,24,24,24,92,24,92,92,24,24,24,24,24,92,92,92,24,24,92,93,92,92,88,88,92,92,94,92,92,88,94,92,92,24,24,24,92,92,24,24,92,24,92,24,24,24,92,92,24,24,92,92,92,92,88,88,92,92,92,95,94,92,92,94,92,92,92,92,93,92,88,88,92,92,92,94,92,95,95,94,92,92,92,24,24,24,92,24,92,92,92,24,24,24,24,92,24,92]),
    ([1,0,1,2,1,0,2,2,2],[92,92,92,92,92,96,92,92,92]),
    ([1,0,1,2,1,1,0,2,2],[97,85,98,98,85,98,98,85,85,98,97])
  ],
  [
    ([1,0,1,2,1,1,1,0,2],[79,79,79,79,79]),
    ([1,0,1,2,2,1,1,0,2],[79,79,79,79,79,79,79,79,99,79,79]),
    ([1,0,1,2,2,2,1,0,2],[79,79,79,79,100,79,79,101,79]),
    ([1,0,2,1,0,2,1,0,2],[102,102,103,102,103,102,102,104,14,14,103,102,102,102,104,102,103,14,103,14,14,103,102,102,103,104,105,103,102,102,14,103,14,14,14,103,104,102,105,105,102,14,102,102,14,103,102,14,102,102,102,14,102,103,14,102,102,105,104,104,104,102,14,14,102,103,14,102,102,103,105,105,103,104,103,102,102,103,103,103,102,102,102,102,103,103,102,102,102,102,102,103,102]),
    ([1,0,2,1,0,2,1,1,2],[106,106,107,106,106,106,106,106,106,106,106,106,106,106,106,106,107,106,106,106,106,108,106,106,106,106,106,106,106,106,106,107,106])
  ],
  [
    ([1,0,2,1,0,2,1,2,1],[106,75,106,106,106,106,106,106,106,106,106,106,75,106,106,106,106,106,109,106,106,106,106,106,106,106,106,106,106,75,106,106,106,106,20,106,106,106,106,106,106,106,106,20,106,106,106,106,106,106,106,106,106,20,106,20,106,106,106,106,20,106,106,106,106,20,106,106,106,106,106,106,20,106,106,106,106,20,106,106,106,106,20,106,20,106,106,106,106,106,106,106,106,106,20,106,106,106,106,106,106,106,106,20,106]),
    ([1,0,2,1,0,2,2,1,1],[110,106,110,106,110,106,106,106,106,106,106,106,106]),
    ([1,0,2,1,0,2,2,1,2],[106,106,106,24,106,106,106,106,106,106,106,106,106,106,106,24,106,24,106,106,106,106,106,106,106,106,106,106,106,106,106,106,106,106,106,24,106]),
    ([1,0,2,1,0,2,2,2,2],[106]),
    ([1,0,2,1,1,1,0,2,2],[111])
  ],
  [
    ([1,0,2,1,2,1,0,2,2],[15,97,15,15,97,97,15,15,31,15,97,31,15,15,97,97,15,15,31,31,15,97,97,97,15,97,15,15,31,31,15,97,97,15,97,15,15]),
    ([1,0,2,2,1,0,2,2,2],[112,112,112,112,112,112,112,112])
  ]
]

private def checkRecipes : List Word → List Nat → Bool
  | [], [] => true
  | w :: ws, i :: is => (recipes[i]?.any fun edits => checkTo w target edits) && checkRecipes ws is
  | _, _ => false

private theorem checkRecipes_sound {ws : List Word} {is : List Nat} (valid : checkRecipes ws is = true)
    (w : Word) (member : w ∈ ws) :
    ∃ small : Word, MarkovEquivalent ⟨3,w⟩ ⟨3,small⟩ ∧ target small = true := by
  induction ws generalizing is with
  | nil => simp at member
  | cons u ws ih =>
    cases is with
    | nil => simp [checkRecipes] at valid
    | cons i is =>
      simp only [checkRecipes,Bool.and_eq_true] at valid
      rcases List.mem_cons.mp member with rfl | later
      · cases h : recipes[i]? with
        | none => simp [h] at valid
        | some edits =>
          have accepted : checkTo w target edits = true := by simpa [h] using valid.1
          exact checkTo_sound accepted
      · exact ih valid.2 later

private def checkEntry (entry : Entry) : Bool :=
  entry.1.length == 9 && checkRecipes (surviving entry.1) entry.2

set_option maxHeartbeats 2500000 in
private theorem roots_eq_cache : roots = batches.flatten.map Prod.fst := by decide +kernel

set_option maxHeartbeats 2800000 in
private theorem checked_batch (batch : List Entry) (member : batch ∈ batches) :
    batch.all checkEntry = true := by
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem checked_root (root : Indices) (member : root ∈ roots) :
    ∃ is : List Nat, checkEntry (root,is) = true := by
  rw [roots_eq_cache] at member
  obtain ⟨⟨indices,refs⟩,listed,same⟩ := List.mem_map.mp member
  obtain ⟨batch,known,within⟩ := List.mem_flatten.mp listed
  cases same
  exact ⟨refs,List.all_eq_true.mp (checked_batch batch known) _ within⟩

private theorem knot_after {a b : Braid} (move : MarkovEquivalent a b) (knot : IsKnot a) : IsKnot b :=
  (isKnot_iff_closureCount _).mpr
    ((closureCount_markov move).symm.trans ((isKnot_iff_closureCount _).mp knot))

private theorem singleton_detection (w : Word) (i : Fin 3)
    (once : (w.map Crossing.index).count i = 1) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases TL₄.fin_three i with rfl | rfl | rfl
  · obtain ⟨small,move,coefficients,_⟩ := LeftDestabilization.trim_left_with_jones w once
    exact move.trans (TL₃.detectsUnknot_of_gaps_le_two ⟨2,small⟩ (by exact Nat.le_refl 2)
      (coefficients.symm.trans unit))
  · exact SingletonCut.detects_for_four_strands_middle_singleton w once knot unit
  · obtain ⟨small,move,coefficients,_⟩ := LeftDestabilization.trim_right_with_jones w once
    exact move.trans (TL₃.detectsUnknot_of_gaps_le_two ⟨2,small⟩ (by exact Nat.le_refl 2)
      (coefficients.symm.trans unit))


private theorem target_detected (w : Word) (matchClass : target w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  simp only [target,Bool.or_eq_true,decide_eq_true_eq] at matchClass
  rcases matchClass with short | singleton
  · exact FourStrandSevenCrossings.detects_for_four_strands_length_le_seven w short knot unit
  · obtain ⟨i,_,once⟩ := List.any_eq_true.mp singleton
    exact singleton_detection w i (beq_iff_eq.mp once) knot unit

private theorem detected_positive (w : Word) (listed : w.map Crossing.index ∈ roots)
    (positive : firstPositive w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  obtain ⟨refs,scanned⟩ := checked_root (w.map Crossing.index) listed
  simp only [checkEntry,Bool.and_eq_true,beq_iff_eq,List.length_map] at scanned
  rcases signed_or_cancel w with signedWord | ⟨small,len,move⟩
  · have member : w ∈ surviving (w.map Crossing.index) := by
      exact List.mem_filter.mpr ⟨signedWord,by simp [positive,TL₄.unitAtTwo_of_unit w unit]⟩
    obtain ⟨small,move,ok⟩ := checkRecipes_sound scanned.2 _ member
    exact move.trans (target_detected small ok (knot_after move knot)
      ((jonesCoefficient_markov move).symm.trans unit))
  · have short : small.length ≤ 7 := by omega
    exact move.markov.trans (FourStrandSevenCrossings.detects_for_four_strands_length_le_seven
      small short (knot_after move.markov knot) ((jonesCoefficient_markov move.markov).symm.trans unit))

private theorem detected_root (w : Word) (listed : w.map Crossing.index ∈ roots)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  by_cases positive : firstPositive w = true
  · exact detected_positive w listed positive knot unit
  let b : Braid := ⟨3,w⟩
  have mirrorPositive : firstPositive b.mirror.word = true := by
    cases w with
    | nil => simp [firstPositive] at positive
    | cons c tail => cases h : c.sign <;> simp_all [b,firstPositive,Braid.mirror,Crossing.mirror,Sign.flip]
  have mirrorMember : b.mirror.word.map Crossing.index ∈ roots := by
    rw [Braid.indices_mirror]
    exact listed
  have mirrorKnot : IsKnot b.mirror := by
    rw [isKnot_iff_closureCount,Braid.indices_mirror]
    exact (isKnot_iff_closureCount b).mp knot
  have mirrorUnit : jonesCoefficient b.mirror = oneCoefficient := by
    funext e
    change jonesCoefficient b.mirror e = oneCoefficient e
    rw [show jonesCoefficient b.mirror e = jonesCoefficient b (-e) from
      ThreeStrand.jonesCoefficient_mirror w e]
    simp [b,unit,oneCoefficient]
  exact (isUnknot_mirror_iff b).mp
    (detected_positive b.mirror.word mirrorMember mirrorPositive mirrorKnot mirrorUnit)

/-- The Jones polynomial detects the unknot among four-strand closures
represented by at most nine crossings. -/
theorem detects_for_four_strands_length_le_nine (w : Word) (length : w.length ≤ 9)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  by_cases short : w.length ≤ 7
  · exact FourStrandSevenCrossings.detects_for_four_strands_length_le_seven w short knot unit
  have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at parity
  have nine : w.length = 9 := by omega
  by_cases singleton : ∃ i : Fin 3, (w.map Crossing.index).count i = 1
  · obtain ⟨i,once⟩ := singleton
    exact singleton_detection w i once knot unit
  obtain ⟨_,_,counts⟩ := GeneratorRepetition.extra_indices ⟨3,w⟩ knot
  have repeated (i : Fin 3) : 2 ≤ (w.map Crossing.index).count i := by
    have once := counts i
    have notOnce : (w.map Crossing.index).count i ≠ 1 := fun h => singleton ⟨i,h⟩
    change (w.map Crossing.index).count i = 1 + _ at once
    omega
  obtain ⟨v,move,listed⟩ := normalization w nine knot repeated
  exact move.trans (detected_root v listed (knot_after move knot) ((jonesCoefficient_markov move).symm.trans unit))

end Jones.FourStrandNine
