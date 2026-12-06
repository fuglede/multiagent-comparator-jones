import Proofs.BraidMarkovReplay
import Proofs.BraidRowRotation

/-! Replay a strand-width reduction exposed by row rotations. -/

namespace Jones.BraidOuterTrimReplay

structure Edit where
  rotateSource : List BraidRowRotation.Edit
  rotateTarget : List BraidRowRotation.Edit
  trimPosition : Nat
  left : Bool
  restore : Nat

private def wordMatches (word : BraidWord n) (b : Braid) : Bool :=
  if equal : b.gaps = n then decide ((equal ▸ b.word) = word) else false

private theorem wordMatches_eq {word : BraidWord n} {b : Braid}
    (verified : wordMatches word b = true) : b = ⟨n,word⟩ := by
  obtain ⟨width,letters⟩ := b
  by_cases same : width = n
  · subst width
    have sameWord : letters = word := by simpa [wordMatches] using verified
    subst letters
    rfl
  · simp [wordMatches,same] at verified

private def trimEdits (edit : Edit) (n : Nat) : List BraidMarkovReplay.Edit :=
  [.trim edit.trimPosition edit.left,.fixed n [.cycle edit.restore]]

def check (source : BraidWord (n+1)) (target : BraidWord n) (edit : Edit) : Bool :=
  (BraidRowRotation.replay source edit.rotateSource).any fun start =>
    (BraidRowRotation.replay target edit.rotateTarget).any fun finish =>
      BraidMarkovReplay.checkTo ⟨n+1,start.target⟩ (wordMatches finish.target) (trimEdits edit n)

theorem check_sound {source : BraidWord (n+1)} {target : BraidWord n} {edit : Edit}
    (checked : check source target edit = true) : MarkovEquivalent ⟨n+1,source⟩ ⟨n,target⟩ := by
  cases startEq : BraidRowRotation.replay source edit.rotateSource with
  | none => simp [check,startEq] at checked
  | some start =>
    cases finishEq : BraidRowRotation.replay target edit.rotateTarget with
    | none => simp [check,startEq,finishEq] at checked
    | some finish =>
      have stepOK : BraidMarkovReplay.checkTo ⟨n+1,start.target⟩ (wordMatches finish.target)
          (trimEdits edit n) = true := by simpa [check,startEq,finishEq] using checked
      obtain ⟨result,moves,verified⟩ := BraidMarkovReplay.checkTo_sound stepOK
      rw [wordMatches_eq verified] at moves
      exact start.sound.trans (moves.trans finish.sound.symm)

end Jones.BraidOuterTrimReplay
