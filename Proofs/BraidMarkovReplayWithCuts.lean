import Proofs.BraidMarkovReplay
import Proofs.SingletonCutReplay
import Proofs.TwelveCrossingDetection

/-! Markov certificates that also collapse an internal singleton generator. -/

namespace Jones.BraidMarkovReplayWithCuts

inductive Edit where
  | markov (edit : BraidMarkovReplay.Edit)
  | singleton (position : Nat)

/-- Apply a checked move to an arbitrary braid. -/
def applyEdit (source : Braid) : Edit → Option {target : Braid // MarkovEquivalent source target}
  | .markov edit => BraidMarkovReplay.applyEdit source edit
  | .singleton position => SingletonCut.collapseAt source position

/-- Execute the sequence of moves while retaining its Markov equivalence proof. -/
def replay (source : Braid) : List Edit → Option {target : Braid // MarkovEquivalent source target}
  | [] => some ⟨source,.refl _⟩
  | edit :: edits => do
    let ⟨middle, first⟩ ← applyEdit source edit
    let ⟨target, rest⟩ ← replay middle edits
    return ⟨target, first.trans rest⟩

/-- Test whether a checked replay reaches a chosen class of braids. -/
def checkTo (source : Braid) (goal : Braid → Bool) (edits : List Edit) : Bool :=
  (replay source edits).any fun target => goal target.val

theorem checkTo_sound {source : Braid} {goal : Braid → Bool} {edits : List Edit}
    (checked : checkTo source goal edits = true) :
    ∃ target, MarkovEquivalent source target ∧ goal target = true := by
  cases h : replay source edits with
  | none => simp [checkTo,h] at checked
  | some target => exact ⟨target.val,target.property,by simpa only [checkTo,h,Option.any_some] using checked⟩

/-- Recognize the one-strand braid with no crossings. -/
def atUnknot (b : Braid) : Bool := b.gaps == 0 && b.word.isEmpty

private theorem eq_unknot_of_atUnknot {b : Braid} (done : atUnknot b = true) : b = unknot := by
  obtain ⟨n,w⟩ := b
  obtain ⟨width,empty⟩ := Bool.and_eq_true_iff.mp done
  have zero : n = 0 := beq_iff_eq.mp width
  subst n
  have nil : w = [] := List.isEmpty_iff.mp empty
  subst w
  rfl

/-- A checked replay to the one-strand empty word proves unknot equivalence. -/
theorem isUnknot_of_replay_to_unknot {source : Braid} {edits : List Edit}
    (checked : checkTo source atUnknot edits = true) : IsUnknot source := by
  obtain ⟨target,move,goal⟩ := checkTo_sound checked
  rw [eq_unknot_of_atUnknot goal] at move
  exact move

/-- Jones detection is already proved through twelve crossings or three strands. -/
def covered (b : Braid) : Bool := decide (b.word.length ≤ 12 ∨ b.gaps ≤ 2)

/-- A replay to an already covered braid settles a unit-Jones knot. -/
theorem isUnknot_of_covered_replay {source : Braid} {edits : List Edit}
    (checked : checkTo source covered edits = true) (knot : IsKnot source)
    (unit : jonesCoefficient source = oneCoefficient) : IsUnknot source := by
  obtain ⟨target,move,goal⟩ := checkTo_sound checked
  have targetUnit := (jonesCoefficient_markov move).symm.trans unit
  refine move.trans ?_
  rcases of_decide_eq_true goal with short | narrow
  · exact TwelveCrossing.detects_for_word_length_le_twelve target short
      (SingletonCut.isKnot_of_markov move knot) targetUnit
  · exact TL₃.detectsUnknot_of_gaps_le_two target narrow targetUnit

end Jones.BraidMarkovReplayWithCuts
