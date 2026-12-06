import Proofs.BraidReductionReplay
import Proofs.ClosurePermutation
import Proofs.FourStrandElevenDetection

/-!
# Five-strand pass words with opposite signs in the final two passes

Cycling one pass changes the first pair of sign masks from `(a,b)` to
`(b, complement a)`. Every orbit therefore has a representative in
which both of the first two passes start with a positive crossing.
-/

namespace Jones.FiveStrandSignedPass

def pass (mask : Fin 16) : BraidWord 4 :=
  (List.finRange 4).map fun i => ⟨i, if mask.val.testBit i.val then .positive else .negative⟩

@[simp] theorem pass_indices (mask : Fin 16) : (pass mask).map Crossing.index = List.finRange 4 := by
  simp [pass,List.map_map,Function.comp_def]

def complement (mask : Fin 16) : Fin 16 := ⟨15-mask.val, by omega⟩

@[simp] theorem complement_twice (a : Fin 16) : complement (complement a) = a := by
  apply Fin.ext
  simp [complement]
  omega

def firstPositive (mask : Fin 16) : Bool := mask.val.testBit 0

@[simp] theorem firstPositive_complement (a : Fin 16) :
    firstPositive (complement a) = !firstPositive a := by
  revert a
  decide +kernel

/-- Two ascending passes followed by the same passes with signs changed in place. -/
def word (a b : Fin 16) : BraidWord 4 :=
  pass a ++ pass b ++ pass (complement a) ++ pass (complement b)

/-- The four ascending passes have the same unsigned order for every pair of masks. -/
def indexOrder : List (Fin 4) := (List.replicate 4 (List.finRange 4)).flatten

@[simp] theorem word_indices (a b : Fin 16) : (word a b).map Crossing.index = indexOrder := by
  simp only [word, indexOrder, List.map_append, pass_indices, List.append_assoc]
  rfl

theorem word_eq_signFlips (a b : Fin 16) :
    word a b = pass a ++ pass b ++ (pass a).map (fun c => ⟨c.index,c.sign.flip⟩) ++
      (pass b).map (fun c => ⟨c.index,c.sign.flip⟩) := by
  have flipped : ∀ mask : Fin 16,
      pass (complement mask) = (pass mask).map (fun c => ⟨c.index,c.sign.flip⟩) := by
    decide +kernel
  simp only [word, flipped]

theorem isKnot (a b : Fin 16) : IsKnot ⟨4,word a b⟩ := by
  change componentCount ((word a b).map fun c => (c.index,Routing.crossed)) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount]
  rw [word_indices]
  decide +kernel

theorem rotate (a b : Fin 16) : MarkovEquivalent ⟨4,word a b⟩ ⟨4,word b (complement a)⟩ := by
  simpa only [word, List.append_assoc, complement_twice] using
    MarkovEquivalent.step (MarkovStep.cycle (pass a) (pass b ++ pass (complement a) ++ pass (complement b)))

theorem rotate_twice (a b : Fin 16) :
    MarkovEquivalent ⟨4,word a b⟩ ⟨4,word (complement a) (complement b)⟩ :=
  (rotate a b).trans (rotate b (complement a))

/-- It suffices to classify the sign pairs whose first two passes start positive. -/
theorem exists_positive_starts (a b : Fin 16) :
    ∃ a' b', firstPositive a' = true ∧ firstPositive b' = true ∧
      MarkovEquivalent ⟨4,word a b⟩ ⟨4,word a' b'⟩ := by
  cases aSign : firstPositive a <;> cases bSign : firstPositive b
  · exact ⟨complement a, complement b, by simp [aSign], by simp [bSign], rotate_twice a b⟩
  · exact ⟨b, complement a, bSign, by simp [aSign], rotate a b⟩
  · refine ⟨complement b, a, by simp [bSign], aSign, ?_⟩
    simpa only [complement_twice] using (rotate_twice a b).trans (rotate (complement a) (complement b))
  · exact ⟨a,b,aSign,bSign,.refl _⟩

theorem detects_of_positive_starts
    (detects : ∀ a b, firstPositive a = true → firstPositive b = true →
      jonesCoefficient ⟨4,word a b⟩ = oneCoefficient → IsUnknot ⟨4,word a b⟩)
    (a b : Fin 16) (unit : jonesCoefficient ⟨4,word a b⟩ = oneCoefficient) : IsUnknot ⟨4,word a b⟩ := by
  obtain ⟨a',b',aSign,bSign,move⟩ := exists_positive_starts a b
  exact move.trans (detects a' b' aSign bSign ((jonesCoefficient_markov move).symm.trans unit))

/-- The shorter word is covered directly or by collapsing a singleton generator. -/
def covered (w : BraidWord 4) : Bool :=
  decide (w.length ≤ 11) ||
    (w.length == 12 && (List.finRange 4).any fun i => (w.map Crossing.index).count i == 1)

/-- Detection through eleven crossings also applies at length twelve after a singleton trim. -/
theorem covered_detects {target : BraidWord 4} (goal : covered target = true)
    (knot : IsKnot ⟨4,target⟩) (unit : jonesCoefficient ⟨4,target⟩ = oneCoefficient) :
    IsUnknot ⟨4,target⟩ := by
  unfold covered at goal
  rcases Bool.or_eq_true_iff.mp goal with short | collapse
  · exact FourStrandEleven.detects_for_word_length_le_eleven ⟨4,target⟩
      (of_decide_eq_true short) knot unit
  · obtain ⟨length, singleton⟩ := Bool.and_eq_true_iff.mp collapse
    obtain ⟨i,_,once⟩ := List.any_eq_true.mp singleton
    obtain ⟨small,_,shorter,collapseMove⟩ := SingletonCut.collapse_singleton_at ⟨4,target⟩ i
      (beq_iff_eq.mp once)
    change small.word.length+1 = target.length at shorter
    have size : target.length = 12 := beq_iff_eq.mp length
    exact collapseMove.trans (FourStrandEleven.detects_for_word_length_le_eleven small (by omega)
      (SingletonCut.isKnot_of_markov collapseMove knot)
      ((jonesCoefficient_markov collapseMove).symm.trans unit))

/-- A fixed-width replay to an already covered word settles a unit-Jones candidate. -/
theorem isUnknot_of_replay {a b : Fin 16} {edits : List (BraidReduction.Edit 4)}
    (accepted : BraidReduction.checkTo (word a b) covered edits = true)
    (unit : jonesCoefficient ⟨4,word a b⟩ = oneCoefficient) : IsUnknot ⟨4,word a b⟩ := by
  obtain ⟨target,move,goal⟩ := BraidReduction.checkTo_sound accepted
  exact move.trans (covered_detects goal (SingletonCut.isKnot_of_markov move (isKnot a b))
    ((jonesCoefficient_markov move).symm.trans unit))

end Jones.FiveStrandSignedPass
