import Proofs.ProjectionOrderSymmetry
import Proofs.SixExcessSignedCover

/-! Replay rotations, commutations, reflection and reversal on unsigned orders. -/

namespace Jones.AdjacentProjection

open BraidOrderSymmetry HorizontalReflection OverlapPartition SignedArtin SingletonCut

inductive SymmetryMove where
  | rotate (cut : Nat)
  | commute (target : List Nat)
  | reflect
  | reverse

def SymmetryMove.apply (n : Nat) (w : List Nat) : SymmetryMove → Option (List Nat)
  | .rotate cut => some (w.drop cut ++ w.take cut)
  | .commute target =>
    if target.all (fun i => decide (i < n)) && normalOrder n target == normalOrder n w then
      some target
    else none
  | .reflect => some (w.map fun i => n - (i+1))
  | .reverse => some w.reverse

private theorem bounded_unsigned (w : BraidWord n) : ∀ i ∈ unsigned w, i < n := by
  intro i listed
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp listed
  exact c.index.isLt

private theorem commute_of_same_normalOrder (w : BraidWord n) (target : List Nat)
    (bound : ∀ i ∈ target, i < n)
    (same : normalOrder n target = normalOrder n (unsigned w)) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.Perm w ∧ Equivalent w v := by
  obtain ⟨_,countsW,tracesW⟩ := normalOrder_realizes n (unsigned w) (bounded_unsigned w)
  obtain ⟨_,countsT,tracesT⟩ := normalOrder_realizes n target bound
  apply lift_unsigned_word w target bound
  · intro i inside
    rw [← countsT i inside, same, countsW i inside]
  · intro i positive inside
    rw [← tracesT i positive inside, same, tracesW i positive inside]

/-- The two unsigned moves that lift to fixed-width Markov equivalences. -/
def SymmetryMove.isMarkov : SymmetryMove → Bool
  | .rotate _ | .commute _ => true
  | .reflect | .reverse => false

private theorem SymmetryMove.markov_lift (step : SymmetryMove) (w : BraidWord n)
    (allowed : step.isMarkov = true) {target : List Nat}
    (checked : step.apply n (unsigned w) = some target) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.Perm w ∧ MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩ := by
  cases step with
  | rotate cut =>
    have move := MarkovStep.cycle (w.take cut) (w.drop cut)
    rw [List.take_append_drop] at move
    exact ⟨w.drop cut ++ w.take cut,
      by simpa only [unsigned,List.map_append,List.map_drop,List.map_take] using Option.some.inj checked,
      List.perm_append_comm.trans (by rw [List.take_append_drop]), .step move⟩
  | commute order =>
    change (if order.all (fun i => decide (i < n)) && normalOrder n order == normalOrder n (unsigned w)
      then some order else none) = some target at checked
    split at checked
    · rename_i passed
      obtain ⟨bounded,same⟩ := Bool.and_eq_true_iff.mp passed
      have bound : ∀ i ∈ order, i < n := fun i member => of_decide_eq_true (List.all_eq_true.mp bounded i member)
      obtain ⟨v,form,perm,move⟩ := commute_of_same_normalOrder w order bound (beq_iff_eq.mp same)
      exact ⟨v,form.trans (Option.some.inj checked),perm,move.markov⟩
    · simp at checked
  | reflect | reverse => cases allowed

private theorem SymmetryMove.sound_withEnds (step : SymmetryMove) (w : BraidWord n) (target : List Nat)
    (checked : step.apply n (unsigned w) = some target)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.length = w.length ∧ IsKnot ⟨n,v⟩ ∧
      jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) ∧
      checkEnds v = checkEnds w := by
  have byMarkov (v : BraidWord n) (indices : unsigned v = target) (perm : v.Perm w)
      (move : MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩) :
      ∃ v : BraidWord n, unsigned v = target ∧ v.length = w.length ∧ IsKnot ⟨n,v⟩ ∧
        jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) ∧
        checkEnds v = checkEnds w :=
    ⟨v,indices,perm.length_eq,isKnot_of_markov move knot,(jonesCoefficient_markov move).symm.trans unit,
      ⟨move.symm.trans,move.trans⟩,checkEnds_perm perm⟩
  cases step with
  | rotate cut =>
    obtain ⟨v,form,perm,move⟩ := (SymmetryMove.rotate cut).markov_lift w rfl checked
    exact byMarkov v form perm move
  | commute order =>
    obtain ⟨v,form,perm,move⟩ := (SymmetryMove.commute order).markov_lift w rfl checked
    exact byMarkov v form perm move
  | reflect =>
    exact ⟨w.map HorizontalReflection.reflectCrossing,
      (reflection_indices w).trans (Option.some.inj checked),List.length_map _,
      knot_reflect knot,(jonesCoefficient_reflect w).trans unit,
      (isUnknot_reflectWord_iff ⟨n,w⟩).symm,checkEnds_reflect w⟩
  | reverse =>
    exact ⟨w.reverse,
      (by simpa only [unsigned,List.map_reverse] using Option.some.inj checked),List.length_reverse,
      (isKnot_reverseWord_iff ⟨n,w⟩).mpr knot,(jonesCoefficient_reverseWord ⟨n,w⟩).trans unit,
      (isUnknot_reverseWord_iff ⟨n,w⟩).symm,checkEnds_perm (List.reverse_perm w)⟩

theorem SymmetryMove.sound (step : SymmetryMove) (w : BraidWord n) (target : List Nat)
    (checked : step.apply n (unsigned w) = some target)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.length = w.length ∧ IsKnot ⟨n,v⟩ ∧
      jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  obtain ⟨v,indices,size,vKnot,vUnit,iff,_⟩ := step.sound_withEnds w target checked knot unit
  exact ⟨v,indices,size,vKnot,vUnit,iff⟩

def replaySymmetry (n : Nat) : List SymmetryMove → List Nat → Option (List Nat)
  | [], w => some w
  | step :: steps, w => (step.apply n w).bind (replaySymmetry n steps)

theorem replaySymmetry_markov (steps : List SymmetryMove) (w : BraidWord n)
    (allowed : steps.all SymmetryMove.isMarkov = true) {target : List Nat}
    (checked : replaySymmetry n steps (unsigned w) = some target) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.Perm w ∧ MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩ := by
  induction steps generalizing w with
  | nil => exact ⟨w,Option.some.inj checked,.refl _, .refl _⟩
  | cons step steps ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp allowed
    cases h : step.apply n (unsigned w) with
    | none => simp [replaySymmetry,h] at checked
    | some middle =>
      obtain ⟨u,form,perm,move⟩ := step.markov_lift w first h
      rw [replaySymmetry,h,← form] at checked
      obtain ⟨v,targetEq,laterPerm,laterMove⟩ := ih u rest checked
      exact ⟨v,targetEq,laterPerm.trans perm,move.trans laterMove⟩

theorem replaySymmetry_sound_withEnds (steps : List SymmetryMove) (w : BraidWord n) (target : List Nat)
    (checked : replaySymmetry n steps (unsigned w) = some target)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.length = w.length ∧ IsKnot ⟨n,v⟩ ∧
      jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) ∧
      checkEnds v = checkEnds w := by
  induction steps generalizing w with
  | nil => exact ⟨w,Option.some.inj checked,rfl,knot,unit,Iff.rfl,rfl⟩
  | cons step steps ih =>
    cases next : step.apply n (unsigned w) with
    | none => simp [replaySymmetry,next] at checked
    | some order =>
      obtain ⟨v,indices,size,vKnot,vUnit,iff,ends⟩ := step.sound_withEnds w order next knot unit
      have rest : replaySymmetry n steps (unsigned v) = some target := by
        simpa [replaySymmetry,next,indices] using checked
      obtain ⟨u,final,finalSize,uKnot,uUnit,finalIff,finalEnds⟩ := ih v rest vKnot vUnit
      exact ⟨u,final,finalSize.trans size,uKnot,uUnit,iff.trans finalIff,finalEnds.trans ends⟩

theorem replaySymmetry_sound (steps : List SymmetryMove) (w : BraidWord n) (target : List Nat)
    (checked : replaySymmetry n steps (unsigned w) = some target)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.length = w.length ∧ IsKnot ⟨n,v⟩ ∧
      jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  obtain ⟨v,indices,size,vKnot,vUnit,iff,_⟩ := replaySymmetry_sound_withEnds steps w target checked knot unit
  exact ⟨v,indices,size,vKnot,vUnit,iff⟩

end Jones.AdjacentProjection
