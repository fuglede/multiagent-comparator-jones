import Proofs.TwoPowerCongruencePruning

/-! Repeat exact sparse reductions until no unit leaf or odd signed pair
remains. Each accepted operation strictly reduces the row and column
count combined. -/

namespace Jones.Khovanov.TwoPowerCongruence

namespace CongruenceSystem

private def combineRows (system : CongruenceSystem) : CongruenceSystem :=
  let reduced := signedRowSystem system.matrix system.target
  ⟨signedRowCount system.matrix,system.columnCount,reduced.1,reduced.2⟩

private theorem combineRows_threshold (system : CongruenceSystem) :
    system.combineRows.threshold = system.threshold := by
  have reduction := oddSignedRowThreshold_eq_threshold system.matrix system.target
  rw [signedRowThreshold,componentThreshold_eq_threshold] at reduction
  exact reduction

private def combineColumns (system : CongruenceSystem) : CongruenceSystem :=
  let reduced := signedColumnSystem system.matrix system.target
  ⟨system.rowCount,signedPairColumnCount system.matrix system.target,reduced.1,reduced.2⟩

private theorem combineColumns_threshold (system : CongruenceSystem) :
    system.combineColumns.threshold = system.threshold :=
  signedColumnSystem_threshold system.matrix system.target

private def keepSmaller (before after : CongruenceSystem) : CongruenceSystem :=
  if after.size < before.size then after else before

private theorem keepSmaller_size_le (before after : CongruenceSystem) :
    (keepSmaller before after).size ≤ before.size := by
  unfold keepSmaller
  split
  · omega
  · exact Nat.le_refl _

private theorem keepSmaller_threshold (before after : CongruenceSystem) (same : after.threshold = before.threshold) :
    (keepSmaller before after).threshold = before.threshold := by
  unfold keepSmaller
  split
  · exact same
  · rfl

private theorem keepSmaller_stalled (before after : CongruenceSystem)
    (stalled : ¬ (keepSmaller before after).size < before.size) :
    keepSmaller before after = before ∧ ¬ after.size < before.size := by
  by_cases smaller : after.size < before.size
  · exact (stalled (by simpa only [keepSmaller,ite_eq_left smaller] using smaller)).elim
  · exact ⟨by simp [keepSmaller,smaller],smaller⟩

private def reductionPass (system : CongruenceSystem) : CongruenceSystem :=
  let pruned := keepSmaller system system.prune
  let rows := keepSmaller pruned pruned.combineRows
  keepSmaller rows rows.combineColumns

private theorem reductionPass_threshold (system : CongruenceSystem) :
    system.reductionPass.threshold = system.threshold := by
  let pruned := keepSmaller system system.prune
  let rows := keepSmaller pruned pruned.combineRows
  exact (keepSmaller_threshold rows _ (combineColumns_threshold rows)).trans
    ((keepSmaller_threshold pruned _ (combineRows_threshold pruned)).trans
      (keepSmaller_threshold system _ system.prune_threshold))

/-- There are no unit leaves or applicable signed row or column pairs. -/
def IsSaturated (system : CongruenceSystem) : Prop :=
  system.hasUnitLeaf = false ∧
    (∀ s, ¬ IsOddPair (fun i => system.matrix i s)) ∧
    (∀ i, system.target i = 0 → ¬ IsOddPair (system.matrix i))

private theorem saturated_of_stalled (system : CongruenceSystem)
    (stalled : ¬ system.reductionPass.size < system.size) : system.IsSaturated := by
  let pruned := keepSmaller system system.prune
  let rows := keepSmaller pruned pruned.combineRows
  have p := keepSmaller_size_le system system.prune
  have r := keepSmaller_size_le pruned pruned.combineRows
  have c := keepSmaller_size_le rows rows.combineColumns
  change pruned.size ≤ system.size at p
  change rows.size ≤ pruned.size at r
  change system.reductionPass.size ≤ rows.size at c
  obtain ⟨prunedEq,noPrune⟩ := keepSmaller_stalled system system.prune (by change ¬ pruned.size < _; omega)
  obtain ⟨rowsEq,noRows⟩ := keepSmaller_stalled pruned pruned.combineRows (by change ¬ rows.size < _; omega)
  obtain ⟨_,noColumns⟩ := keepSmaller_stalled rows rows.combineColumns (by change ¬ system.reductionPass.size < _; omega)
  have prunedEq : pruned = system := prunedEq
  have rowsEq : rows = system := rowsEq.trans prunedEq
  rw [prunedEq] at noRows
  rw [rowsEq] at noColumns
  refine ⟨?_,?_,?_⟩
  · cases hasLeaf : system.hasUnitLeaf with
    | false => rfl
    | true => exact (noPrune (system.prune_size_lt_of_hasUnitLeaf hasLeaf)).elim
  · intro s pair
    have reduces := signedRowCount_lt_of_column_oddPair system.matrix pair
    apply noRows
    change signedRowCount system.matrix + system.columnCount < system.rowCount + system.columnCount
    omega
  · intro i zero pair
    have reduces := signedPairColumnCount_lt_of_zero_oddPair system.matrix system.target zero pair
    apply noColumns
    change system.rowCount + signedPairColumnCount system.matrix system.target < system.rowCount + system.columnCount
    omega

/-- Apply complete reduction passes while the combined dimension decreases. -/
def saturate (system : CongruenceSystem) : CongruenceSystem :=
  let next := system.reductionPass
  if _decreases : next.size < system.size then saturate next else system
termination_by system.size

theorem saturate_threshold (system : CongruenceSystem) : system.saturate.threshold = system.threshold := by
  fun_induction saturate system
  · rename_i system next decreases ih
    exact ih.trans (reductionPass_threshold system)
  · rfl

theorem saturate_isSaturated (system : CongruenceSystem) : system.saturate.IsSaturated := by
  fun_induction saturate system
  · assumption
  · rename_i system next stalled
    exact saturated_of_stalled system stalled

private theorem saturate_stalled (system : CongruenceSystem) :
    ¬ system.saturate.reductionPass.size < system.saturate.size := by
  fun_induction saturate system <;> assumption

theorem saturate_idempotent (system : CongruenceSystem) : system.saturate.saturate = system.saturate := by
  conv => lhs; rw [saturate]
  exact dite_eq_right (saturate_stalled system)

end CongruenceSystem

/-- Exact threshold after exhausting unit leaves and odd signed pairs. -/
def saturatedThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  let reduced := (CongruenceSystem.ofMatrix a b).saturate
  componentThreshold reduced.matrix reduced.target

theorem saturatedThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    saturatedThreshold a b = threshold r c a b := by
  rw [saturatedThreshold,componentThreshold_eq_threshold]
  exact (CongruenceSystem.saturate_threshold _).trans (CongruenceSystem.threshold_ofMatrix a b)

/-- Incidence check on the saturated system. -/
def saturatedIncidenceProfile (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (baseExponent : Nat) : IncidenceProfile :=
  let reduced := (CongruenceSystem.ofMatrix a b).saturate
  activeIncidenceProfile reduced.matrix reduced.target baseExponent

theorem threshold_saturated_incidence_weight_bound (a : Fin r → Fin c → Int)
    (b : Fin r → Int) (base : Nat) (checked : (saturatedIncidenceProfile a b (base+1)).checked = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ (saturatedIncidenceProfile a b (base+1)).maxTargetWeight := by
  let input := CongruenceSystem.ofMatrix a b
  let reduced := input.saturate
  have reducedThreshold := (CongruenceSystem.saturate_threshold input).trans
    ((CongruenceSystem.threshold_ofMatrix a b).trans finite)
  exact threshold_checked_incidence_weight_bound_of_active_blocks
    reduced.matrix reduced.target base checked e reducedThreshold started

end Jones.Khovanov.TwoPowerCongruence
