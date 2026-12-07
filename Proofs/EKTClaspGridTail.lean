import Proofs.BraidHandle
import Proofs.BraidMarkovReplay
import Proofs.BraidOuterTrimReplay
import Proofs.GaussBraidClosure
import Proofs.SingletonCutReplay

/-! Markov certificate for the braid at the 13-column grid checkpoint. -/

namespace Jones.EKT

open GaussReidemeister

private def gridTailWord : List Int :=
  [1, -3, 4, 3, 2, -4, -5, 4, -3, -4, 5, 4, 3, 2, 1, -3, -4, -5, -2, -3, -4, 2, 1]

private theorem gridTailWord_valid : (ofSignedWord 5 gridTailWord).isSome := by decide +kernel

/-- The signed braid word read at the 13-column checkpoint. -/
def gridTailBraid : Braid := (ofSignedWord 5 gridTailWord).get gridTailWord_valid

private inductive Edit where
  | markov (edit : BraidMarkovReplay.Edit)
  | singleton (position : Nat)
  | handle (cut inside neighbor : Nat)

private def apply (source : Braid) : Edit → Option {target : Braid // MarkovEquivalent source target}
  | .markov edit => BraidMarkovReplay.applyEdit source edit
  | .singleton position => SingletonCut.collapseAt source position
  | .handle cut inside neighbor => BraidHandle.expandAt source cut inside neighbor

private def replay (source : Braid) : List Edit → Option {target : Braid // MarkovEquivalent source target}
  | [] => some ⟨source,.refl _⟩
  | edit :: rest => do
    let first ← apply source edit
    let last ← replay first.val rest
    return ⟨last.val,first.property.trans last.property⟩

private def tailEdits : List Edit :=
  [.handle 6 3 3,
   .markov (.fixed 5 [.cycle 24,.cancel 0 0]),
   .markov (.fixed 5 [.cycle 5,.cancel 0 0]),
   .handle 18 2 3,
   .markov (.fixed 5 [.cycle 20,.cancel 0 0]),
   .markov (.fixed 5 [.cycle 17,.braid 0 1 3]),
   .handle 2 4 3,
   .handle 0 3 3,
   .markov (.fixed 5 [.cycle 6,.cancel 0 1]),
   .markov (.fixed 5 [.cycle 18,.cancel 0 1]),
   .singleton 13,
   .markov (.fixed 4 [.cycle 15,.cancel 0 0]),
   .handle 9 1 3,
   .markov (.fixed 4 [.cycle 10,.cancel 0 3]),
   .handle 5 1 1,
   .handle 2 2 0,
   .handle 7 5 1,
   .handle 11 3 1,
   .handle 11 2 2,
   .markov (.fixed 4 [.cycle 6,.braid 0 0 1]),
   .handle 4 5 1,
   .singleton 3,
   .markov (.fixed 3 [.cycle 10,.cancel 0 0]),
   .markov (.fixed 3 [.cycle 8,.cancel 0 0]),
   .handle 4 1 2,
   .markov (.fixed 3 [.cycle 2,.cancel 0 0]),
   .singleton 3,
   .handle 2 1 0,
   .singleton 1,
   .markov (.fixed 1 [.cycle 2,.cancel 0 0]),
   .singleton 0]

private def atUnknot (source : Braid) : Bool :=
  (replay source tailEdits).any (fun b => b.val.gaps == 0)

private theorem checkedTail : atUnknot gridTailBraid = true := by decide +kernel

/-- The 23-crossing braid at the end of the grid search is an unknot. -/
theorem gridTailBraid_isUnknot : IsUnknot gridTailBraid := by
  have checked := checkedTail
  cases found : replay gridTailBraid tailEdits with
  | none => simp [atUnknot,found] at checked
  | some result =>
    have width : result.val.gaps = 0 := by simpa [atUnknot,found] using checked
    obtain ⟨⟨gaps,word⟩,moves⟩ := result
    change gaps = 0 at width
    subst gaps
    cases word with
    | nil => exact moves
    | cons crossing _ => exact Fin.elim0 crossing.index

private def beforeTailWord : List Int :=
  [2, -4, 5, 4, 3, -1, -2, -3, -4, -5, 6, 5, 4, 3, 2, 1, -5, -6, 5, -4, -5, 6,
   5, 4, 3, 2, -4, -5, -6, -3, -4, -5, 3, 2]

private theorem beforeTailWord_valid : (ofSignedWord 6 beforeTailWord).isSome := by decide +kernel

/-- The seven-strand word at the preceding grid cut. -/
def gridBeforeTailBraid : Braid := (ofSignedWord 6 beforeTailWord).get beforeTailWord_valid

/-- One row transfer exposes the outer crossing that can be removed. -/
theorem gridBeforeTailBraid_markov_tail : MarkovEquivalent gridBeforeTailBraid gridTailBraid := by
  apply BraidOuterTrimReplay.check_sound (edit := ⟨[⟨10,6,23,5,18⟩],[],5,false,18⟩)
  decide +kernel

theorem gridBeforeTailBraid_isUnknot : IsUnknot gridBeforeTailBraid :=
  gridBeforeTailBraid_markov_tail.trans gridTailBraid_isUnknot

end Jones.EKT
