import Proofs.SixExcessMatchingPruning
import Proofs.BraidReductionReplay

/-!
# Replay of six-excess shortening certificates
-/

namespace Jones.OverlapPartition

open BoundaryMatchingTransfer BraidReduction AdjacentProjection

/-- The batched Jones test on one unsigned order, with the filters of the
signed cover. -/
def sixExcessBatch (model : Model (n+1) (Fin size)) (order : List Nat) :
    List (BraidWord (n+1)) :=
  (unitSigningsAtTwo model (order.map (Fin.ofNat (n+1)))).filter retainSixExcessSigning

theorem mem_sixExcessBatch (model : Model (n+1) (Fin size)) (w : BraidWord (n+1))
    (listed : w ∈ sixExcessSignedWords (n+1)) (passes : unitAtTwo model w = true) :
    w ∈ sixExcessBatch model (unsigned w) := by
  have indices : (unsigned w).map (Fin.ofNat (n+1)) = w.map Crossing.index := by
    simp [unsigned, List.map_map, Function.comp_def]
  rw [sixExcessBatch, indices]
  exact List.mem_filter.mpr ⟨mem_unitSigningsAtTwo model w passes,
    (mem_sixExcessSignedWords_iff w).mp listed |>.2⟩

/-- A fixed-width representative can finish within nine crossings or
exhibit a singleton without increasing crossing excess beyond six. -/
def shorteningTarget (w : BraidWord n) : Bool :=
  w.length ≤ 9 || (w.length ≤ n+6 && (List.finRange n).any (fun i =>
    (w.map Crossing.index).count i == 1))

theorem shorteningTarget_sound (w : BraidWord n) (target : shorteningTarget w = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    IsUnknot ⟨n,w⟩ ∨ ∃ small : Braid, MarkovEquivalent ⟨n,w⟩ small ∧
      small.gaps < n ∧ small.word.length ≤ small.gaps+6 := by
  simp only [shorteningTarget, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq] at target
  rcases target with short | ⟨bound,i,_,once⟩
  · exact .inl (detectsUnknot_of_word_length_le_nine ⟨n,w⟩ knot unit short)
  · obtain ⟨small,gaps,letters,move⟩ := SingletonCut.collapse_singleton_at ⟨n,w⟩ i once
    change small.gaps+1 = n at gaps
    change small.word.length+1 = w.length at letters
    exact .inr ⟨small,move,by omega,by omega⟩

/-- Replay one recipe per signing, with the given exceptions allowed when
a recipe is absent. -/
def checkShorteningBatch (recipes : Array (List (Edit n))) (exceptions : List (BraidWord n)) :
    List (BraidWord n) → List (Option Nat) → Bool
  | [], [] => true
  | w :: ws, r :: rs =>
    (match r with
    | none => exceptions.contains w
    | some i => recipes[i]?.any fun edits => checkTo w shorteningTarget edits) &&
      checkShorteningBatch recipes exceptions ws rs
  | _, _ => false

theorem checkShorteningBatch_sound (recipes : Array (List (Edit n)))
    (exceptions : List (BraidWord n)) (words : List (BraidWord n)) (refs : List (Option Nat))
    (checked : checkShorteningBatch recipes exceptions words refs = true)
    (w : BraidWord n) (member : w ∈ words) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    w ∈ exceptions ∨ IsUnknot ⟨n,w⟩ ∨ ∃ small : Braid, MarkovEquivalent ⟨n,w⟩ small ∧
      small.gaps < n ∧ small.word.length ≤ small.gaps+6 := by
  induction words generalizing refs with
  | nil => simp at member
  | cons a words ih =>
    cases refs with
    | nil => simp [checkShorteningBatch] at checked
    | cons r refs =>
      simp only [checkShorteningBatch, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | rest
      · cases r with
        | none => exact .inl (List.contains_iff_mem.mp checked.1)
        | some i =>
          cases h : recipes[i]? with
          | none => simp [h] at checked
          | some edits =>
            have ok : checkTo w shorteningTarget edits = true := by simpa [h] using checked.1
            obtain ⟨target,move,passes⟩ := checkTo_sound ok
            rcases shorteningTarget_sound target passes (SingletonCut.isKnot_of_markov move knot)
              ((jonesCoefficient_markov move).symm.trans unit) with solved | ⟨small,more,width,length⟩
            · exact .inr (.inl (move.trans solved))
            · exact .inr (.inr ⟨small,move.trans more,width,length⟩)
      · exact ih refs checked.2 rest

end Jones.OverlapPartition
