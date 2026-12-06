import Proofs.ProjectionOrderSymmetry

/-! Replay rotations, commutations and horizontal reflection on unsigned orders. -/

namespace Jones.AdjacentProjection

open BraidOrderSymmetry HorizontalReflection OverlapPartition SignedArtin SingletonCut

inductive SymmetryMove where
  | rotate (cut : Nat)
  | commute (target : List Nat)
  | reflect

def SymmetryMove.apply (n : Nat) (w : List Nat) : SymmetryMove → Option (List Nat)
  | .rotate cut => some (w.drop cut ++ w.take cut)
  | .commute target =>
    if target.all (fun i => decide (i < n)) && normalOrder n target == normalOrder n w then
      some target
    else none
  | .reflect => some (w.map fun i => n - (i+1))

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

theorem SymmetryMove.sound (step : SymmetryMove) (w : BraidWord n) (target : List Nat)
    (checked : step.apply n (unsigned w) = some target)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.length = w.length ∧ IsKnot ⟨n,v⟩ ∧
      jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  have byMarkov (v : BraidWord n) (indices : unsigned v = target) (size : v.length = w.length)
      (move : MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩) :
      ∃ v : BraidWord n, unsigned v = target ∧ v.length = w.length ∧ IsKnot ⟨n,v⟩ ∧
        jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) :=
    ⟨v,indices,size,isKnot_of_markov move knot,(jonesCoefficient_markov move).symm.trans unit,
      ⟨move.symm.trans,move.trans⟩⟩
  cases step with
  | rotate cut =>
    have move := MarkovStep.cycle (w.take cut) (w.drop cut)
    rw [List.take_append_drop] at move
    exact byMarkov (w.drop cut ++ w.take cut)
      (by simpa only [unsigned,List.map_append,List.map_drop,List.map_take] using Option.some.inj checked)
      (List.perm_append_comm.trans (by rw [List.take_append_drop])).length_eq (.step move)
  | commute order =>
    change (if order.all (fun i => decide (i < n)) && normalOrder n order == normalOrder n (unsigned w)
      then some order else none) = some target at checked
    split at checked
    · rename_i passed
      obtain ⟨bounded,same⟩ := Bool.and_eq_true_iff.mp passed
      have bound : ∀ i ∈ order, i < n := fun i hi => of_decide_eq_true (List.all_eq_true.mp bounded i hi)
      obtain ⟨v,indices,perm,move⟩ := commute_of_same_normalOrder w order bound (beq_iff_eq.mp same)
      exact byMarkov v (indices.trans (Option.some.inj checked)) perm.length_eq move.markov
    · simp at checked
  | reflect =>
    exact ⟨w.map HorizontalReflection.reflectCrossing,
      (reflection_indices w).trans (Option.some.inj checked),List.length_map _,
      knot_reflect knot,(jonesCoefficient_reflect w).trans unit,
      (isUnknot_reflectWord_iff ⟨n,w⟩).symm⟩

def replaySymmetry (n : Nat) : List SymmetryMove → List Nat → Option (List Nat)
  | [], w => some w
  | step :: steps, w => (step.apply n w).bind (replaySymmetry n steps)

theorem replaySymmetry_sound (steps : List SymmetryMove) (w : BraidWord n) (target : List Nat)
    (checked : replaySymmetry n steps (unsigned w) = some target)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.length = w.length ∧ IsKnot ⟨n,v⟩ ∧
      jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  induction steps generalizing w with
  | nil => exact ⟨w,Option.some.inj checked,rfl,knot,unit,Iff.rfl⟩
  | cons step steps ih =>
    cases next : step.apply n (unsigned w) with
    | none => simp [replaySymmetry,next] at checked
    | some order =>
      obtain ⟨v,indices,size,vKnot,vUnit,iff⟩ := step.sound w order next knot unit
      have rest : replaySymmetry n steps (unsigned v) = some target := by
        simpa [replaySymmetry,next,indices] using checked
      obtain ⟨u,final,finalSize,uKnot,uUnit,finalIff⟩ := ih v rest vKnot vUnit
      exact ⟨u,final,finalSize.trans size,uKnot,uUnit,iff.trans finalIff⟩

end Jones.AdjacentProjection
