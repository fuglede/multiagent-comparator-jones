import Proofs.BraidOrderSymmetry

/-! Row reversal alone preserves the defining Markov relation. -/

namespace Jones.BraidOrderSymmetry

open SignedArtin

/-- Reverse the order of the crossings without changing indices or signs. -/
def reverseWord (b : Braid) : Braid := ⟨b.gaps, b.word.reverse⟩

@[simp] theorem reverseWord_twice (b : Braid) : reverseWord (reverseWord b) = b := by
  cases b
  simp [reverseWord]

private theorem artin_reverse {u v : BraidWord n} (move : BraidStep u v) :
    Equivalent u.reverse v.reverse := by
  induction move with
  | cancel i s => cases s <;> exact .step (.cancel i _)
  | commute i j far => exact (Equivalent.step (.commute i j far)).symm
  | braid i j adjacent => exact .step (.braid i j adjacent)
  | context front back _ ih =>
    simpa only [List.reverse_append, List.append_assoc] using ih.context back.reverse front.reverse

theorem markov_reverse {a b : Braid} (move : MarkovEquivalent a b) :
    MarkovEquivalent (reverseWord a) (reverseWord b) := by
  induction move with
  | step step =>
    cases step with
    | artin h => exact (artin_reverse h).markov
    | cycle u v =>
      simpa only [reverseWord, List.reverse_append] using
        MarkovEquivalent.step (.cycle v.reverse u.reverse)
    | @stabilize n w s =>
      have stabilize := MarkovEquivalent.step (MarkovStep.stabilize w.reverse s)
      have rotate := MarkovEquivalent.step
        (MarkovStep.cycle (w.reverse.map Crossing.widen) [⟨Fin.last n,s⟩])
      simpa only [reverseWord, List.reverse_append, List.reverse_singleton, List.map_reverse] using
        stabilize.trans rotate
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

theorem isUnknot_reverseWord_iff (b : Braid) : IsUnknot (reverseWord b) ↔ IsUnknot b := by
  constructor
  · intro h
    simpa only [IsUnknot, reverseWord_twice, show reverseWord unknot = unknot from rfl] using
      markov_reverse h
  · intro h
    exact markov_reverse h

/-- Reflect the gap indices without changing row order. -/
def reflectWord (b : Braid) : Braid := ⟨b.gaps, b.word.map HorizontalReflection.reflectCrossing⟩

theorem isUnknot_reflectWord_iff (b : Braid) : IsUnknot (reflectWord b) ↔ IsUnknot b := by
  have same : reflectWord b = reverseReflect (reverseWord b) := by
    cases b
    simp [reflectWord, reverseReflect, reverseWord]
  rw [same, isUnknot_reverseReflect_iff, isUnknot_reverseWord_iff]

end Jones.BraidOrderSymmetry
