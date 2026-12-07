import Proofs.LeftDestabilization

/-! Reversing both the row order and the gap order respects the Markov presentation. -/

namespace Jones.BraidOrderSymmetry

open HorizontalReflection SignedArtin

/-- Reverse a braid word and reflect the indices of its crossings. -/
def reverseReflect (b : Braid) : Braid := ⟨b.gaps, b.word.reverse.map reflectCrossing⟩

private theorem reflect_twice (c : Crossing n) :
    reflectCrossing (reflectCrossing c) = c := by
  cases c
  simp [reflectCrossing]

@[simp] theorem reverseReflect_twice (b : Braid) :
    reverseReflect (reverseReflect b) = b := by
  cases b
  simp [reverseReflect, List.map_reverse, List.map_map, Function.comp_def, reflect_twice]

private theorem far_reflect {i j : Fin n} (far : i.val + 1 < j.val) :
    j.rev.val + 1 < i.rev.val := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_rev]
  omega

private theorem adjacent_reflect {i j : Fin n} (adjacent : i.val + 1 = j.val) :
    j.rev.val + 1 = i.rev.val := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_rev]
  omega

private theorem artin_reverseReflect {u v : BraidWord n} (move : BraidStep u v) :
    Equivalent (u.reverse.map reflectCrossing) (v.reverse.map reflectCrossing) := by
  induction move with
  | cancel i s => cases s <;> exact .step (.cancel i.rev _)
  | commute i j far => exact .step (.commute j.rev i.rev (far_reflect far))
  | braid i j adjacent => exact (Equivalent.step (.braid j.rev i.rev (adjacent_reflect adjacent))).symm
  | context front back _ ih =>
    simpa only [List.reverse_append, List.map_append, List.append_assoc] using
      ih.context (back.reverse.map reflectCrossing) (front.reverse.map reflectCrossing)

theorem markov_reverseReflect {a b : Braid} (move : MarkovEquivalent a b) :
    MarkovEquivalent (reverseReflect a) (reverseReflect b) := by
  induction move with
  | step step =>
    cases step with
    | artin h => exact (artin_reverseReflect h).markov
    | cycle u v => simpa only [reverseReflect, List.reverse_append, List.map_append] using
        MarkovEquivalent.step (.cycle (v.reverse.map reflectCrossing) (u.reverse.map reflectCrossing))
    | @stabilize n w s =>
      let old := w.reverse.map reflectCrossing
      let edge : Crossing (n+1) := ⟨0, s⟩
      have lift : (w.map Crossing.widen).reverse.map reflectCrossing =
          old.map LeftDestabilization.shiftCrossing := by
        simp [old, ← List.map_reverse, List.map_map, Function.comp_def, reflectCrossing,
          Crossing.widen, LeftDestabilization.shiftCrossing, Fin.rev_castSucc]
      have rotate := MarkovEquivalent.step (.cycle (old.map LeftDestabilization.shiftCrossing) [edge])
      have step := (LeftDestabilization.left_stabilization old s).symm.trans rotate
      simpa only [reverseReflect, List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_cons, List.map_nil, reflectCrossing, Fin.rev_last, lift, edge, old] using step
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

theorem isUnknot_reverseReflect_iff (b : Braid) : IsUnknot (reverseReflect b) ↔ IsUnknot b := by
  constructor
  · intro h
    simpa only [IsUnknot, reverseReflect_twice, show reverseReflect unknot = unknot from rfl]
      using markov_reverseReflect h
  · intro h
    exact markov_reverseReflect h

end Jones.BraidOrderSymmetry
