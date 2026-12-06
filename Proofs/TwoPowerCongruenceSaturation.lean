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

private theorem size_scaleTarget (system : CongruenceSystem) (factor : Int) :
    (system.scaleTarget factor).size = system.size := rfl

private theorem keepSmaller_scaleTarget (before after : CongruenceSystem) (factor : Int) :
    keepSmaller (before.scaleTarget factor) (after.scaleTarget factor) =
      (keepSmaller before after).scaleTarget factor := by
  by_cases smaller : after.size < before.size <;>
    simp [keepSmaller,size_scaleTarget,smaller]

private theorem combineRows_scaleTarget (system : CongruenceSystem) (factor : Int) :
    (system.scaleTarget factor).combineRows = system.combineRows.scaleTarget factor := by
  cases system
  simp only [combineRows,scaleTarget,signedRowSystem_scale_target]

private theorem combineColumns_scaleTarget (system : CongruenceSystem) {factor : Int} (nonzero : factor ≠ 0) :
    (system.scaleTarget factor).combineColumns = system.combineColumns.scaleTarget factor := by
  cases system with
  | mk r c a b =>
    exact congrArg (fun data : Σ k, (Fin r → Fin k → Int) × (Fin r → Int) =>
      (⟨r,data.1,data.2.1,data.2.2⟩ : CongruenceSystem))
      (signedColumnSystem_scale_target a b nonzero)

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

private theorem reductionPass_scaleTarget (system : CongruenceSystem) {factor : Int} (nonzero : factor ≠ 0) :
    (system.scaleTarget factor).reductionPass = system.reductionPass.scaleTarget factor := by
  simp only [reductionPass,prune_scaleTarget _ nonzero,keepSmaller_scaleTarget,
    combineRows_scaleTarget,combineColumns_scaleTarget _ nonzero]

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

/-- Saturation commutes with multiplying the target by a nonzero integer. -/
theorem saturate_scaleTarget (system : CongruenceSystem) {factor : Int} (nonzero : factor ≠ 0) :
    (system.scaleTarget factor).saturate = system.saturate.scaleTarget factor := by
  fun_induction saturate system
  · rename_i system next decreases ih
    have scaledDecreases : (system.scaleTarget factor).reductionPass.size < (system.scaleTarget factor).size := by
      rw [reductionPass_scaleTarget _ nonzero,size_scaleTarget,size_scaleTarget]
      exact decreases
    conv => lhs; rw [saturate,dite_eq_left scaledDecreases,reductionPass_scaleTarget _ nonzero]
    exact ih
  · rename_i system next stalled
    have scaledStalled : ¬ (system.scaleTarget factor).reductionPass.size < (system.scaleTarget factor).size := by
      rw [reductionPass_scaleTarget _ nonzero,size_scaleTarget,size_scaleTarget]
      exact stalled
    conv => lhs; rw [saturate,dite_eq_right scaledStalled]

/-- The system has a rational solution, given by a common denominator and integer numerators. -/
def RationallySoluble (system : CongruenceSystem) : Prop :=
  ∃ (m : Int) (x : Fin system.columnCount → Int), m ≠ 0 ∧
    ∀ i, dot (List.finRange system.columnCount) (system.matrix i) x = m * system.target i

/-- An integral functional separating the target from the columns
certifies rational nonsolvability. -/
theorem not_rationallySoluble_of_annihilator (system : CongruenceSystem) (w : Fin system.rowCount → Int)
    (annihilates : ∀ s, dot (List.finRange system.rowCount) w (fun i => system.matrix i s) = 0)
    (detects : dot (List.finRange system.rowCount) w system.target ≠ 0) : ¬ system.RationallySoluble := by
  rintro ⟨m,x,nonzero,eq⟩
  let value := m * dot (List.finRange system.rowCount) w system.target
  have valueNonzero : value ≠ 0 := Int.mul_ne_zero nonzero detects
  let j := value.natAbs
  have solution : Soluble j (List.finRange system.rowCount) system.matrix (fun i => m * system.target i) :=
    ⟨x,fun i _ => by rw [eq i,Int.sub_self]; exact Int.dvd_zero _⟩
  have divides := soluble_pairing_dvd j _ _ _ solution w (fun s => by rw [annihilates]; exact Int.dvd_zero _)
  rw [dot_scale_right] at divides
  have absDivides : (2 : Nat)^j ∣ value.natAbs := by
    simpa only [Int.natAbs_pow,show (2 : Int).natAbs = 2 from rfl] using Int.natAbs_dvd_natAbs.mpr divides
  have positive : 0 < value.natAbs := Nat.pos_of_ne_zero (fun h => valueNonzero (Int.natAbs_eq_zero.mp h))
  exact (Nat.not_le_of_lt (Nat.lt_two_pow_self (n := j))) (Nat.le_of_dvd positive absDivides)

private theorem rationallySoluble_iff_exists_scaled_threshold (system : CongruenceSystem) :
    system.RationallySoluble ↔ ∃ factor : Int, factor ≠ 0 ∧ (system.scaleTarget factor).threshold = none := by
  constructor
  · rintro ⟨factor,x,nonzero,eq⟩
    exact ⟨factor,nonzero,(threshold_none_iff _ _ _ _).mpr ⟨1,x,by decide,fun i _ => by
      simpa only [scaleTarget,Int.one_mul] using eq i⟩⟩
  · rintro ⟨factor,nonzero,soluble⟩
    obtain ⟨m,x,odd,eq⟩ := (threshold_none_iff _ _ _ _).mp soluble
    have mNonzero : m ≠ 0 := by omega
    refine ⟨m * factor,x,Int.mul_ne_zero mNonzero nonzero,fun i => ?_⟩
    simpa only [scaleTarget,Int.mul_assoc] using eq i (List.mem_finRange i)

/-- The sparse reductions preserve the rational column span test for the target. -/
theorem saturate_rationallySoluble_iff (system : CongruenceSystem) :
    system.saturate.RationallySoluble ↔ system.RationallySoluble := by
  rw [rationallySoluble_iff_exists_scaled_threshold,rationallySoluble_iff_exists_scaled_threshold]
  apply exists_congr
  intro factor
  constructor <;> rintro ⟨nonzero,eq⟩ <;> refine ⟨nonzero,?_⟩
  · rwa [← saturate_scaleTarget _ nonzero,saturate_threshold] at eq
  · rwa [← saturate_scaleTarget _ nonzero,saturate_threshold]

/-- Affine leaf substitution preserves rational solvability as well as congruences. -/
theorem pruneAffine_rationallySoluble_iff (system : CongruenceSystem) :
    system.pruneAffine.RationallySoluble ↔ system.RationallySoluble := by
  rw [rationallySoluble_iff_exists_scaled_threshold,rationallySoluble_iff_exists_scaled_threshold]
  simp only [← pruneAffine_scaleTarget,pruneAffine_threshold]

/-- Weighted incidence after substituting every surviving unit leaf. -/
def affineIncidenceProfile (system : CongruenceSystem) (baseExponent : Nat) : IncidenceProfile :=
  let reduced := system.saturate.pruneAffine
  activeIncidenceProfile reduced.matrix reduced.target baseExponent

theorem threshold_affine_incidence_weight_bound (system : CongruenceSystem) (base : Nat)
    (checked : (system.affineIncidenceProfile (base+1)).checked = true)
    (e : Nat) (finite : system.threshold = some e) (started : base+1 ≤ e) :
    2^e ≤ (system.affineIncidenceProfile (base+1)).maxTargetWeight := by
  let reduced := system.saturate.pruneAffine
  have reducedThreshold : reduced.threshold = some e :=
    (pruneAffine_threshold system.saturate).trans ((saturate_threshold system).trans finite)
  exact threshold_checked_incidence_weight_bound_of_active_blocks
    reduced.matrix reduced.target base checked e reducedThreshold started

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
