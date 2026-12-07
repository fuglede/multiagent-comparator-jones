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

private def saturateWith (reduce : CongruenceSystem → CongruenceSystem) (system : CongruenceSystem) :
    CongruenceSystem :=
  let next := reduce system
  if _decreases : next.size < system.size then saturateWith reduce next else system
termination_by system.size

private theorem saturateWith_threshold (reduce : CongruenceSystem → CongruenceSystem)
    (preserves : ∀ system, (reduce system).threshold = system.threshold) (system : CongruenceSystem) :
    (saturateWith reduce system).threshold = system.threshold := by
  fun_induction saturateWith reduce system
  · rename_i system next decreases ih
    exact ih.trans (preserves system)
  · rfl

private theorem saturateWith_stalled (reduce : CongruenceSystem → CongruenceSystem) (system : CongruenceSystem) :
    ¬ (reduce (saturateWith reduce system)).size < (saturateWith reduce system).size := by
  fun_induction saturateWith reduce system <;> assumption

private theorem saturateWith_idempotent (reduce : CongruenceSystem → CongruenceSystem) (system : CongruenceSystem) :
    saturateWith reduce (saturateWith reduce system) = saturateWith reduce system := by
  conv => lhs; rw [saturateWith]
  exact dite_eq_right (saturateWith_stalled reduce system)

private theorem saturateWith_smaller_or_equal (reduce : CongruenceSystem → CongruenceSystem)
    (system : CongruenceSystem) :
    (saturateWith reduce system).size < system.size ∨ saturateWith reduce system = system := by
  fun_induction saturateWith reduce system
  · rename_i system next decreases ih
    refine .inl ?_
    rcases ih with smaller | eq
    · exact Nat.lt_trans smaller decreases
    · simpa only [eq] using decreases
  · exact .inr rfl

private theorem saturateWith_scaleTarget (reduce : CongruenceSystem → CongruenceSystem)
    (system : CongruenceSystem) (factor : Int)
    (scale : ∀ system, reduce (system.scaleTarget factor) = (reduce system).scaleTarget factor) :
    saturateWith reduce (system.scaleTarget factor) = (saturateWith reduce system).scaleTarget factor := by
  fun_induction saturateWith reduce system
  · rename_i system next decreases ih
    have scaledDecreases : (reduce (system.scaleTarget factor)).size < (system.scaleTarget factor).size := by
      rw [scale,size_scaleTarget,size_scaleTarget]
      exact decreases
    conv => lhs; rw [saturateWith,dite_eq_left scaledDecreases,scale]
    exact ih
  · rename_i system next stalled
    have scaledStalled : ¬ (reduce (system.scaleTarget factor)).size < (system.scaleTarget factor).size := by
      rw [scale,size_scaleTarget,size_scaleTarget]
      exact stalled
    conv => lhs; rw [saturateWith,dite_eq_right scaledStalled]

/-- Apply complete reduction passes while the combined dimension decreases. -/
def saturate (system : CongruenceSystem) : CongruenceSystem := saturateWith reductionPass system

theorem saturate_threshold (system : CongruenceSystem) : system.saturate.threshold = system.threshold :=
  saturateWith_threshold reductionPass reductionPass_threshold system

theorem saturate_isSaturated (system : CongruenceSystem) : system.saturate.IsSaturated :=
  saturated_of_stalled system.saturate (saturateWith_stalled reductionPass system)

theorem saturate_idempotent (system : CongruenceSystem) : system.saturate.saturate = system.saturate :=
  saturateWith_idempotent reductionPass system

/-- Saturation commutes with multiplying the target by a nonzero integer. -/
theorem saturate_scaleTarget (system : CongruenceSystem) {factor : Int} (nonzero : factor ≠ 0) :
    (system.scaleTarget factor).saturate = system.saturate.scaleTarget factor :=
  saturateWith_scaleTarget reductionPass system factor (fun system => reductionPass_scaleTarget system nonzero)

private def affinePass (system : CongruenceSystem) : CongruenceSystem := system.saturate.pruneAffine

/-- Alternate signed reductions and unit-leaf substitution until neither reduces the system. -/
def saturateAffine (system : CongruenceSystem) : CongruenceSystem := saturateWith affinePass system

theorem saturateAffine_threshold (system : CongruenceSystem) : system.saturateAffine.threshold = system.threshold :=
  saturateWith_threshold affinePass (fun system => system.saturate.pruneAffine_threshold.trans system.saturate_threshold)
    system

theorem saturateAffine_idempotent (system : CongruenceSystem) :
    system.saturateAffine.saturateAffine = system.saturateAffine :=
  saturateWith_idempotent affinePass system

theorem saturateAffine_scaleTarget (system : CongruenceSystem) {factor : Int} (nonzero : factor ≠ 0) :
    (system.scaleTarget factor).saturateAffine = system.saturateAffine.scaleTarget factor := by
  apply saturateWith_scaleTarget affinePass system factor
  intro system
  simp only [affinePass,saturate_scaleTarget _ nonzero,pruneAffine_scaleTarget]

/-- The terminal system has no applicable signed pairs or unit leaves, including nonzero-target rows. -/
theorem saturateAffine_isSaturated (system : CongruenceSystem) :
    system.saturateAffine.IsSaturated ∧ system.saturateAffine.hasAffineUnitLeaf = false := by
  let terminal := system.saturateAffine
  have stalled : ¬ (affinePass terminal).size < terminal.size := saturateWith_stalled affinePass system
  have same : terminal.saturate = terminal :=
    (saturateWith_smaller_or_equal reductionPass terminal).resolve_left (fun smaller =>
      stalled (Nat.lt_of_le_of_lt terminal.saturate.pruneAffine_size_le smaller))
  have signed := terminal.saturate_isSaturated
  rw [same] at signed
  refine ⟨signed,?_⟩
  cases found : terminal.hasAffineUnitLeaf with
  | false => rfl
  | true =>
    apply False.elim
    apply stalled
    rw [affinePass,same]
    exact terminal.pruneAffine_size_lt_of_hasAffineUnitLeaf found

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

/-- Restrict an integer system to one component of its support graph. -/
def supportBlock (system : CongruenceSystem) (B : List Vertex) : CongruenceSystem :=
  ⟨(blockRows system.rowCount B).length,(blockColumns system.columnCount B).length,
    blockMatrix system.matrix B,blockTarget system.target B⟩

private theorem supportBlock_scaleTarget (system : CongruenceSystem) (B : List Vertex) (factor : Int) :
    (system.scaleTarget factor).supportBlock B = (system.supportBlock B).scaleTarget factor := rfl

private theorem activeSupportBlocks_scaleTarget (system : CongruenceSystem) {factor : Int}
    (nonzero : factor ≠ 0) :
    activeSupportBlocks (system.scaleTarget factor).matrix (system.scaleTarget factor).target =
      activeSupportBlocks system.matrix system.target := by
  have same : (fun i : Fin system.rowCount => (factor * system.target i) != 0) =
      (fun i => system.target i != 0) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [Int.mul_eq_zero,nonzero]
  simp only [scaleTarget,activeSupportBlocks,same]

private theorem threshold_none_iff_soluble_every_exponent (system : CongruenceSystem) :
    system.threshold = none ↔
      ∀ j, Soluble j (List.finRange system.rowCount) system.matrix system.target := by
  constructor
  · intro unbounded j
    have allowed : Allows system.threshold j := by simp [unbounded,Allows]
    exact (threshold_valid j _ _ _ _).mpr allowed
  · intro soluble
    cases h : system.threshold with
    | none => rfl
    | some e =>
      have allowed : Allows system.threshold (e+1) := (threshold_valid (e+1) _ _ _ _).mp (soluble (e+1))
      rw [h] at allowed
      exact (Nat.not_succ_le_self e allowed).elim

private theorem scaleTarget_threshold_none (system : CongruenceSystem) (factor : Int)
    (unbounded : system.threshold = none) : (system.scaleTarget factor).threshold = none := by
  obtain ⟨m,x,odd,eq⟩ := (threshold_none_iff _ _ _ _).mp unbounded
  apply (threshold_none_iff _ _ _ _).mpr
  refine ⟨m,fun s => factor * x s,odd,fun i hi => ?_⟩
  change dot (List.finRange system.columnCount) (system.matrix i) (fun s => factor * x s) =
    m * (factor * system.target i)
  rw [dot_scale_right,eq i hi]
  ac_rfl

private theorem scaleTarget_scaleTarget (system : CongruenceSystem) (first next : Int) :
    (system.scaleTarget first).scaleTarget next = system.scaleTarget (next * first) := by
  cases system
  simp only [scaleTarget,Int.mul_assoc]

private theorem exists_common_block_factor (system : CongruenceSystem) (blocks : List (List Vertex))
    (localSoluble : ∀ B ∈ blocks, (system.supportBlock B).RationallySoluble) :
    ∃ factor : Int, factor ≠ 0 ∧ ∀ B ∈ blocks, ((system.supportBlock B).scaleTarget factor).threshold = none := by
  induction blocks with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons B rest ih =>
    obtain ⟨m,hm,first⟩ := (rationallySoluble_iff_exists_scaled_threshold _).mp
      (localSoluble B List.mem_cons_self)
    obtain ⟨n,hn,tail⟩ := ih (fun C hC => localSoluble C (List.mem_cons_of_mem _ hC))
    refine ⟨n*m,Int.mul_ne_zero hn hm,fun C hC => ?_⟩
    rcases List.mem_cons.mp hC with rfl | inTail
    · simpa only [scaleTarget_scaleTarget] using scaleTarget_threshold_none _ n first
    · simpa only [scaleTarget_scaleTarget,Int.mul_comm m n] using
        scaleTarget_threshold_none _ m (tail C inTail)

/-- The rational column-span test decomposes over the components meeting the target. -/
theorem rationallySoluble_iff_activeSupportBlocks (system : CongruenceSystem) :
    system.RationallySoluble ↔
      ∀ B ∈ activeSupportBlocks system.matrix system.target, (system.supportBlock B).RationallySoluble := by
  constructor
  · intro rationale B active
    obtain ⟨factor,nonzero,unbounded⟩ := (rationallySoluble_iff_exists_scaled_threshold system).mp rationale
    apply (rationallySoluble_iff_exists_scaled_threshold _).mpr
    refine ⟨factor,nonzero,(threshold_none_iff_soluble_every_exponent _).mpr fun j => ?_⟩
    let scaled := system.scaleTarget factor
    have scaledActive : B ∈ activeSupportBlocks scaled.matrix scaled.target := by
      rwa [activeSupportBlocks_scaleTarget system nonzero]
    have soluble := (threshold_none_iff_soluble_every_exponent scaled).mp unbounded j
    have localSoluble := (soluble_iff_activeSupportBlocks scaled.matrix scaled.target j).mp soluble B scaledActive
    rw [← supportBlock_scaleTarget]
    exact localSoluble
  · intro localSoluble
    obtain ⟨factor,nonzero,unbounded⟩ := exists_common_block_factor system _ localSoluble
    apply (rationallySoluble_iff_exists_scaled_threshold system).mpr
    refine ⟨factor,nonzero,(threshold_none_iff_soluble_every_exponent _).mpr fun j => ?_⟩
    let scaled := system.scaleTarget factor
    apply (soluble_iff_activeSupportBlocks scaled.matrix scaled.target j).mpr
    intro B active
    have originalActive : B ∈ activeSupportBlocks system.matrix system.target :=
      activeSupportBlocks_scaleTarget system nonzero ▸ active
    have localResult := (threshold_none_iff_soluble_every_exponent _).mp (unbounded B originalActive) j
    rw [← supportBlock_scaleTarget] at localResult
    exact localResult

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

/-- Alternating affine and signed reductions preserve rational solvability. -/
theorem saturateAffine_rationallySoluble_iff (system : CongruenceSystem) :
    system.saturateAffine.RationallySoluble ↔ system.RationallySoluble := by
  rw [rationallySoluble_iff_exists_scaled_threshold,rationallySoluble_iff_exists_scaled_threshold]
  apply exists_congr
  intro factor
  constructor <;> rintro ⟨nonzero,eq⟩ <;> refine ⟨nonzero,?_⟩
  · rwa [← saturateAffine_scaleTarget _ nonzero,saturateAffine_threshold] at eq
  · rwa [← saturateAffine_scaleTarget _ nonzero,saturateAffine_threshold]

private def duplicateColumnPass (system : CongruenceSystem) : CongruenceSystem :=
  system.deduplicateColumns.saturateAffine

/-- Remove duplicate columns and exhaust sparse reductions until the dimensions stabilize. -/
def saturateDuplicateColumns (system : CongruenceSystem) : CongruenceSystem :=
  saturateWith duplicateColumnPass system

theorem saturateDuplicateColumns_threshold (system : CongruenceSystem) :
    system.saturateDuplicateColumns.threshold = system.threshold :=
  saturateWith_threshold duplicateColumnPass (fun system =>
    system.deduplicateColumns.saturateAffine_threshold.trans system.deduplicateColumns_threshold) system

theorem saturateDuplicateColumns_scaleTarget (system : CongruenceSystem) {factor : Int} (nonzero : factor ≠ 0) :
    (system.scaleTarget factor).saturateDuplicateColumns = system.saturateDuplicateColumns.scaleTarget factor := by
  apply saturateWith_scaleTarget duplicateColumnPass system factor
  intro system
  simp only [duplicateColumnPass,deduplicateColumns_scaleTarget,saturateAffine_scaleTarget _ nonzero]

/-- Duplicate-column saturation preserves the rational span test. -/
theorem saturateDuplicateColumns_rationallySoluble_iff (system : CongruenceSystem) :
    system.saturateDuplicateColumns.RationallySoluble ↔ system.RationallySoluble := by
  rw [rationallySoluble_iff_exists_scaled_threshold,rationallySoluble_iff_exists_scaled_threshold]
  apply exists_congr
  intro factor
  constructor <;> rintro ⟨nonzero,eq⟩ <;> refine ⟨nonzero,?_⟩
  · rwa [← saturateDuplicateColumns_scaleTarget _ nonzero,saturateDuplicateColumns_threshold] at eq
  · rwa [← saturateDuplicateColumns_scaleTarget _ nonzero,saturateDuplicateColumns_threshold]

/-- Use the checked profile with the smaller target weight before or after repeating affine passes. -/
def affineIncidenceProfile (system : CongruenceSystem) (baseExponent : Nat) : IncidenceProfile :=
  let first := system.saturate.pruneAffine
  let final := first.saturateAffine
  let before := activeIncidenceProfile first.matrix first.target baseExponent
  let after := activeIncidenceProfile final.matrix final.target baseExponent
  if after.checked = true ∧ (before.checked = false ∨ after.maxTargetWeight < before.maxTargetWeight) then
    after
  else before

/-- Repeating the passes preserves a successful first check and can lower its weight. -/
theorem affineIncidenceProfile_le_of_checked (system : CongruenceSystem) (baseExponent : Nat)
    (checked : (activeIncidenceProfile system.saturate.pruneAffine.matrix
      system.saturate.pruneAffine.target baseExponent).checked = true) :
    let before := activeIncidenceProfile system.saturate.pruneAffine.matrix
      system.saturate.pruneAffine.target baseExponent
    (system.affineIncidenceProfile baseExponent).checked = true ∧
      (system.affineIncidenceProfile baseExponent).maxTargetWeight ≤ before.maxTargetWeight := by
  dsimp only [affineIncidenceProfile]
  split
  · rename_i improve
    refine ⟨improve.1,Nat.le_of_lt (improve.2.resolve_left ?_)⟩
    rw [checked]
    decide
  · exact ⟨checked,Nat.le_refl _⟩

theorem threshold_affine_incidence_weight_bound (system : CongruenceSystem) (base : Nat)
    (checked : (system.affineIncidenceProfile (base+1)).checked = true)
    (e : Nat) (finite : system.threshold = some e) (started : base+1 ≤ e) :
    2^e ≤ (system.affineIncidenceProfile (base+1)).maxTargetWeight := by
  let first := system.saturate.pruneAffine
  let final := first.saturateAffine
  have firstThreshold : first.threshold = some e :=
    (pruneAffine_threshold system.saturate).trans ((saturate_threshold system).trans finite)
  dsimp only [affineIncidenceProfile] at checked ⊢
  split
  · rename_i improve
    exact threshold_checked_incidence_weight_bound_of_active_blocks
      final.matrix final.target base improve.1 e (first.saturateAffine_threshold.trans firstThreshold) started
  · rename_i keep
    have firstChecked : (activeIncidenceProfile first.matrix first.target (base+1)).checked = true := by
      simpa only [keep,ite_false] using checked
    exact threshold_checked_incidence_weight_bound_of_active_blocks
      first.matrix first.target base firstChecked e firstThreshold started

/-- Remove the common content of each column before testing the rational span. -/
def normalizeColumns (system : CongruenceSystem) : CongruenceSystem :=
  { system with matrix := normalizeColumnEntries system.matrix }

private theorem prod_ne_zero_of_entries {values : List Int}
    (nonzero : ∀ v ∈ values, v ≠ 0) : values.prod ≠ 0 := by
  induction values with
  | nil => decide
  | cons v values ih =>
    rw [List.prod_cons]
    exact Int.mul_ne_zero (nonzero v List.mem_cons_self)
      (ih fun w hw => nonzero w (List.mem_cons_of_mem _ hw))

private theorem dvd_prod_of_mem {v : Int} {values : List Int} (member : v ∈ values) :
    v ∣ values.prod := by
  induction values with
  | nil => simp at member
  | cons w values ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp member with rfl | tail
    · exact Int.dvd_mul_right _ _
    · exact Int.dvd_mul_of_dvd_right (ih tail)

/-- Column content leaves the rational column span unchanged. -/
theorem normalizeColumns_rationallySoluble_iff (system : CongruenceSystem) :
    system.normalizeColumns.RationallySoluble ↔ system.RationallySoluble := by
  let a := system.matrix
  let columns := List.finRange system.columnCount
  constructor
  · rintro ⟨m,x,nonzero,eq⟩
    change Fin system.columnCount → Int at x
    change ∀ i : Fin system.rowCount, dot columns (normalizeColumnEntries a i) x = m * system.target i at eq
    let contents := columns.map (columnContent a)
    let common := contents.prod
    have commonNonzero : common ≠ 0 := prod_ne_zero_of_entries (by
      intro v member
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp member
      exact columnContent_ne_zero a s)
    let y (s : Fin system.columnCount) := common / columnContent a s * x s
    have scaled (i : Fin system.rowCount) :
        dot columns (a i) y = dot columns (normalizeColumnEntries a i) (fun s => common * x s) := by
      unfold dot
      congr 1
      apply List.map_congr_left
      intro s hs
      have factor : columnContent a s * (common / columnContent a s) = common :=
        Int.mul_ediv_cancel' (dvd_prod_of_mem (List.mem_map_of_mem hs))
      change a i s * (common / columnContent a s * x s) =
        normalizeColumnEntries a i s * (common * x s)
      calc
        _ = normalizeColumnEntries a i s * (columnContent a s * (common / columnContent a s) * x s) := by
          rw [← columnContent_mul_normalizeColumnEntries a i s]
          ac_rfl
        _ = _ := by rw [factor]
    refine ⟨common * m,y,Int.mul_ne_zero commonNonzero nonzero,fun i => ?_⟩
    rw [scaled,dot_scale_right,eq i,Int.mul_assoc]
  · rintro ⟨m,x,nonzero,eq⟩
    exact ⟨m,fun s => columnContent a s * x s,nonzero,fun i =>
      (dot_normalizeColumnEntries_mul_content a i x).trans (eq i)⟩

private theorem normalizeColumns_allows (system : CongruenceSystem) (j : Nat)
    (allowed : Allows system.threshold j) : Allows system.normalizeColumns.threshold j := by
  have soluble := (threshold_valid j _ _ system.matrix system.target).mpr allowed
  exact (threshold_valid j _ _ _ _).mp
    (soluble_normalizeColumnEntries j system.matrix system.target soluble)

private def normalizedColumnPass (system : CongruenceSystem) : CongruenceSystem :=
  system.normalizeColumns.saturateDuplicateColumns

/-- Alternate column normalization and exact sparse reductions while the dimensions decrease.
Apply the final normalization even when it leaves the dimensions unchanged. -/
def saturateNormalizedColumns (system : CongruenceSystem) : CongruenceSystem :=
  (saturateWith normalizedColumnPass system).normalizeColumns

private theorem normalizedColumnPass_allows (system : CongruenceSystem) (j : Nat)
    (allowed : Allows system.threshold j) : Allows (normalizedColumnPass system).threshold j := by
  rw [normalizedColumnPass,saturateDuplicateColumns_threshold]
  exact normalizeColumns_allows system j allowed

private theorem saturateWith_normalizedColumnPass_allows (system : CongruenceSystem) (j : Nat) :
    Allows system.threshold j → Allows (saturateWith normalizedColumnPass system).threshold j := by
  fun_induction saturateWith normalizedColumnPass system
  · rename_i system next decreases ih
    exact fun allowed => ih (normalizedColumnPass_allows system j allowed)
  · exact id

/-- Every solution of the original congruence carries over at the same exponent. -/
theorem saturateNormalizedColumns_allows (system : CongruenceSystem) (j : Nat)
    (allowed : Allows system.threshold j) : Allows system.saturateNormalizedColumns.threshold j :=
  normalizeColumns_allows _ j (saturateWith_normalizedColumnPass_allows system j allowed)

private theorem saturateWith_normalizedColumnPass_rationallySoluble_iff (system : CongruenceSystem) :
    (saturateWith normalizedColumnPass system).RationallySoluble ↔ system.RationallySoluble := by
  fun_induction saturateWith normalizedColumnPass system
  · rename_i system next decreases ih
    exact ih.trans ((saturateDuplicateColumns_rationallySoluble_iff system.normalizeColumns).trans
      (normalizeColumns_rationallySoluble_iff system))
  · rfl

/-- Repeated content removal and sparse reduction preserve rational solvability. -/
theorem saturateNormalizedColumns_rationallySoluble_iff (system : CongruenceSystem) :
    system.saturateNormalizedColumns.RationallySoluble ↔ system.RationallySoluble :=
  (normalizeColumns_rationallySoluble_iff _).trans
    (saturateWith_normalizedColumnPass_rationallySoluble_iff system)

/-- The final normalized system admits no further exact column and affine reductions. -/
theorem saturateNormalizedColumns_saturateDuplicateColumns (system : CongruenceSystem) :
    system.saturateNormalizedColumns.saturateDuplicateColumns = system.saturateNormalizedColumns := by
  let terminal := saturateWith normalizedColumnPass system
  rcases saturateWith_smaller_or_equal duplicateColumnPass terminal.normalizeColumns with smaller | same
  · have stalled := saturateWith_stalled normalizedColumnPass system
    exact (stalled (show (normalizedColumnPass terminal).size < terminal.size from smaller)).elim
  · exact same

private def improveIncidenceProfile (before : IncidenceProfile) (candidate : Unit → IncidenceProfile) :
    IncidenceProfile :=
  if before.checked = true ∧ before.maxTargetWeight = 0 then before else
    let after := candidate ()
    if after.checked = true ∧ (before.checked = false ∨ after.maxTargetWeight < before.maxTargetWeight) then
      after
    else before

private theorem improveIncidenceProfile_le_of_checked (before : IncidenceProfile)
    (candidate : Unit → IncidenceProfile) (checked : before.checked = true) :
    (improveIncidenceProfile before candidate).checked = true ∧
      (improveIncidenceProfile before candidate).maxTargetWeight ≤ before.maxTargetWeight := by
  dsimp only [improveIncidenceProfile]
  split
  · exact ⟨checked,Nat.le_refl _⟩
  · split
    · rename_i improve
      refine ⟨improve.1,Nat.le_of_lt (improve.2.resolve_left ?_)⟩
      rw [checked]
      decide
    · exact ⟨checked,Nat.le_refl _⟩

private theorem le_improveIncidenceProfile_of_checked (before : IncidenceProfile)
    (candidate : Unit → IncidenceProfile) (order : Nat)
    (first : before.checked = true → order ≤ before.maxTargetWeight)
    (later : (candidate ()).checked = true → order ≤ (candidate ()).maxTargetWeight)
    (checked : (improveIncidenceProfile before candidate).checked = true) :
    order ≤ (improveIncidenceProfile before candidate).maxTargetWeight := by
  dsimp only [improveIncidenceProfile] at checked ⊢
  split
  · rename_i done
    exact first done.1
  · rename_i nonzeroOrUnchecked
    rw [ite_eq_right nonzeroOrUnchecked] at checked
    split
    · rename_i improve
      exact later improve.1
    · rename_i keep
      exact first (by simpa only [ite_eq_right keep] using checked)

private def duplicateIncidenceProfile (system : CongruenceSystem) (baseExponent : Nat) : IncidenceProfile :=
  improveIncidenceProfile (system.affineIncidenceProfile baseExponent)
    (fun _ => system.saturateDuplicateColumns.affineIncidenceProfile baseExponent)

private theorem threshold_duplicate_incidence_weight_bound (system : CongruenceSystem) (base : Nat)
    (checked : (system.duplicateIncidenceProfile (base+1)).checked = true)
    (e : Nat) (finite : system.threshold = some e) (started : base+1 ≤ e) :
    2^e ≤ (system.duplicateIncidenceProfile (base+1)).maxTargetWeight :=
  le_improveIncidenceProfile_of_checked _ _ (2^e)
    (fun first => threshold_affine_incidence_weight_bound system base first e finite started)
    (fun later => threshold_affine_incidence_weight_bound system.saturateDuplicateColumns base later e
      (system.saturateDuplicateColumns_threshold.trans finite) started) checked

/-- Compare the incidence profiles from one normalization and from repeated normalization. -/
def normalizedIncidenceProfile (system : CongruenceSystem) (baseExponent : Nat) : IncidenceProfile :=
  let first := system.saturateAffine.normalizeColumns
  improveIncidenceProfile (first.duplicateIncidenceProfile baseExponent)
    (fun _ => first.saturateNormalizedColumns.affineIncidenceProfile baseExponent)

/-- Repeating normalization preserves a successful first affine weight bound. -/
theorem normalizedIncidenceProfile_le_of_affine_checked (system : CongruenceSystem) (baseExponent : Nat)
    (checked : (system.saturateAffine.normalizeColumns.affineIncidenceProfile baseExponent).checked = true) :
    let before := system.saturateAffine.normalizeColumns.affineIncidenceProfile baseExponent
    (system.normalizedIncidenceProfile baseExponent).checked = true ∧
      (system.normalizedIncidenceProfile baseExponent).maxTargetWeight ≤ before.maxTargetWeight := by
  have first := improveIncidenceProfile_le_of_checked _
    (fun _ => system.saturateAffine.normalizeColumns.saturateDuplicateColumns.affineIncidenceProfile baseExponent)
    checked
  have final := improveIncidenceProfile_le_of_checked _
    (fun _ => system.saturateAffine.normalizeColumns.saturateNormalizedColumns.affineIncidenceProfile baseExponent)
    first.1
  exact ⟨final.1,Nat.le_trans final.2 first.2⟩

private theorem rationallySoluble_of_threshold_none (system : CongruenceSystem)
    (unbounded : system.threshold = none) : system.RationallySoluble := by
  obtain ⟨m,x,odd,eq⟩ := (threshold_none_iff _ _ _ _).mp unbounded
  exact ⟨m,x,by omega,fun i => eq i (List.mem_finRange i)⟩

private theorem order_le_of_reduced_threshold (reduced : CongruenceSystem) (base e weight : Nat)
    (allowed : Allows reduced.threshold e) (started : base+1 ≤ e) (excluded : ¬ reduced.RationallySoluble)
    (bound : ∀ f, reduced.threshold = some f → base+1 ≤ f → 2^f ≤ weight) :
    2^e ≤ weight := by
  cases endpoint : reduced.threshold with
  | none => exact (excluded (rationallySoluble_of_threshold_none reduced endpoint)).elim
  | some f =>
    rw [endpoint] at allowed
    have le : e ≤ f := allowed
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) le)
      (bound f endpoint (Nat.le_trans started le))

/-- After rational exclusion, the normalized incidence weight bounds the original obstruction order. -/
theorem threshold_normalized_incidence_weight_bound (system : CongruenceSystem) (base : Nat)
    (checked : (system.normalizedIncidenceProfile (base+1)).checked = true)
    (excluded : ¬ system.RationallySoluble)
    (e : Nat) (finite : system.threshold = some e) (started : base+1 ≤ e) :
    2^e ≤ (system.normalizedIncidenceProfile (base+1)).maxTargetWeight := by
  let first := system.saturateAffine
  let normalized := first.normalizeColumns
  have firstThreshold : first.threshold = some e := system.saturateAffine_threshold.trans finite
  have firstAllowed : Allows first.threshold e := by rw [firstThreshold]; exact Nat.le_refl _
  have allowed := normalizeColumns_allows first e firstAllowed
  have rationallyExcluded : ¬ normalized.RationallySoluble :=
    fun h => excluded ((saturateAffine_rationallySoluble_iff system).mp
      ((normalizeColumns_rationallySoluble_iff first).mp h))
  apply le_improveIncidenceProfile_of_checked _ _ (2^e) _ _ checked
  · intro firstChecked
    exact order_le_of_reduced_threshold normalized base e _ allowed started rationallyExcluded
      (fun f endpoint within => threshold_duplicate_incidence_weight_bound normalized base firstChecked f endpoint within)
  · intro finalChecked
    let final := normalized.saturateNormalizedColumns
    have finalExcluded : ¬ final.RationallySoluble :=
      fun h => rationallyExcluded ((saturateNormalizedColumns_rationallySoluble_iff normalized).mp h)
    exact order_le_of_reduced_threshold final base e _ (normalized.saturateNormalizedColumns_allows e allowed)
      started finalExcluded (fun f endpoint within =>
        threshold_affine_incidence_weight_bound final base finalChecked f endpoint within)

/-- A congruence at the tested exponent gives a rational solution when it exceeds the checked weight. -/
theorem rationallySoluble_of_normalized_incidence (system : CongruenceSystem) (base : Nat)
    (checked : (system.normalizedIncidenceProfile (base+1)).checked = true)
    (weight : (system.normalizedIncidenceProfile (base+1)).maxTargetWeight < 2^(base+1))
    (modular : Soluble (base+1) (List.finRange system.rowCount) system.matrix system.target) :
    system.RationallySoluble := by
  apply Classical.byContradiction
  intro excluded
  cases endpoint : system.threshold with
  | none => exact excluded (rationallySoluble_of_threshold_none system endpoint)
  | some e =>
    have allowed : Allows system.threshold (base+1) := (threshold_valid _ _ _ _ _).mp modular
    rw [endpoint] at allowed
    have started : base+1 ≤ e := allowed
    have bound := threshold_normalized_incidence_weight_bound system base checked excluded e endpoint started
    have compare := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) started
    exact (Nat.not_le_of_lt weight) (Nat.le_trans compare bound)

/-- Contract the columns of one support component. -/
def contractSupportBlock (system : CongruenceSystem) (B : List Vertex) :
    PairContraction (blockRows system.rowCount B).length (blockColumns system.columnCount B).length :=
  contractPairColumns (blockMatrix system.matrix B) (blockTarget system.target B)

/-- Check the contracted target bounds only in components meeting the target. -/
def checkActivePairContractions (system : CongruenceSystem) (j : Nat) : Bool :=
  (activeSupportBlocks system.matrix system.target).all fun B =>
    let final := system.contractSupportBlock B
    final.hasZeroMatrix && decide (final.maxTargetWeight < 2^j)

/-- Successful contraction checks on all active components lift a congruence rationally. -/
theorem rationallySoluble_of_checkActivePairContractions (system : CongruenceSystem) (j : Nat)
    (soluble : Soluble j (List.finRange system.rowCount) system.matrix system.target)
    (checked : system.checkActivePairContractions j = true) : system.RationallySoluble := by
  apply system.rationallySoluble_iff_activeSupportBlocks.mpr
  intro B active
  have localSoluble := (soluble_iff_activeSupportBlocks system.matrix system.target j).mp soluble B active
  have localChecked := List.all_eq_true.mp checked B active
  have tests := Bool.and_eq_true_iff.mp localChecked
  have solution := rationallySoluble_of_pairContraction (blockMatrix system.matrix B)
    (blockTarget system.target B) j localSoluble tests.1 (of_decide_eq_true tests.2)
  simpa only [RationalValid,RationallySoluble,supportBlock,List.mem_finRange,true_implies] using solution

/-- A rational obstruction occurs in an active component. After contraction,
that component has a column with at least three surviving entries or a nonzero
residual target divisible by the original modulus. -/
theorem active_pair_contraction_obstruction (system : CongruenceSystem) (j : Nat)
    (soluble : Soluble j (List.finRange system.rowCount) system.matrix system.target)
    (excluded : ¬ system.RationallySoluble) :
    ∃ B ∈ activeSupportBlocks system.matrix system.target,
      ¬ (system.supportBlock B).RationallySoluble ∧
      let block := system.supportBlock B
      let final := system.contractSupportBlock B
      (∃ s, 3 ≤ (final.rows.filter (fun i => final.matrix i s != 0)).length) ∨
        ∃ i ∈ final.rows, final.target i ≠ 0 ∧ (2 : Int)^j ∣ final.target i ∧
          ∃ w, RationalValid (List.finRange block.rowCount) block.matrix block.target (.inr w) ∧
            dot (List.finRange block.rowCount) w block.target = final.target i := by
  have found : ∃ B ∈ activeSupportBlocks system.matrix system.target,
      ¬ (system.supportBlock B).RationallySoluble := by
    apply Classical.byContradiction
    intro missing
    apply excluded
    apply system.rationallySoluble_iff_activeSupportBlocks.mpr
    intro B active
    exact Classical.byContradiction fun h => missing ⟨B,active,h⟩
  obtain ⟨B,active,localExcluded⟩ := found
  let final := system.contractSupportBlock B
  refine ⟨B,active,localExcluded,?_⟩
  by_cases checked : final.hasZeroMatrix = true
  · right
    have localSoluble := (soluble_iff_activeSupportBlocks system.matrix system.target j).mp soluble B active
    have rawExcluded : ¬ ∃ m x, RationalValid (List.finRange (blockRows system.rowCount B).length)
        (blockMatrix system.matrix B) (blockTarget system.target B) (.inl (m,x)) := by
      simpa only [RationalValid,RationallySoluble,supportBlock,List.mem_finRange,true_implies] using localExcluded
    exact contractPairColumns_nonzero_residual _ _ j localSoluble rawExcluded checked
  · left
    apply Classical.byContradiction
    intro missing
    apply checked
    apply final.hasZeroMatrix_iff.mpr
    intro i hi s
    apply Classical.byContradiction
    intro nonzero
    exact missing ⟨s,contractPairColumns_support_of_nonzero (blockMatrix system.matrix B)
      (blockTarget system.target B) i hi s nonzero⟩

/-- Use only odd pivots when contracting a support component. -/
def contractOddSupportBlock (system : CongruenceSystem) (B : List Vertex) :
    PairContraction (blockRows system.rowCount B).length (blockColumns system.columnCount B).length :=
  contractOddPairColumns (blockMatrix system.matrix B) (blockTarget system.target B)

/-- An active block attains the exact finite threshold. Odd contractions either
exhibit it in a residual target or leave a nonzero column that is dense or even. -/
theorem active_odd_pair_contraction_exact_obstruction (system : CongruenceSystem) (e : Nat)
    (finite : system.threshold = some e) :
    ∃ B ∈ activeSupportBlocks system.matrix system.target,
      let block := system.supportBlock B
      let final := system.contractOddSupportBlock B
      block.threshold = some e ∧
        ((∃ i ∈ final.rows, (2 : Int)^e ∣ final.target i ∧ ¬ (2 : Int)^(e+1) ∣ final.target i ∧
            ∃ w, RationalValid (List.finRange block.rowCount) block.matrix block.target (.inr w) ∧
              dot (List.finRange block.rowCount) w block.target = final.target i) ∨
          ∃ s, (∃ i ∈ final.rows, final.matrix i s ≠ 0) ∧
            (3 ≤ (final.rows.filter (fun i => final.matrix i s != 0)).length ∨
              ∀ i ∈ final.rows, final.matrix i s % 2 = 0)) := by
  obtain ⟨B,active,endpoint⟩ := exists_activeSupportBlock_of_finite_threshold system.matrix system.target e finite
  let final := system.contractOddSupportBlock B
  refine ⟨B,active,endpoint,?_⟩
  by_cases checked : final.hasZeroMatrix = true
  · left
    exact contractOddPairColumns_exact_residual _ _ e endpoint checked
  · right
    have remains : ∃ s, ∃ i ∈ final.rows, final.matrix i s ≠ 0 := by
      apply Classical.byContradiction
      intro missing
      apply checked
      apply final.hasZeroMatrix_iff.mpr
      intro i hi s
      exact Classical.byContradiction fun nonzero => missing ⟨s,i,hi,nonzero⟩
    obtain ⟨s,i,hi,nonzero⟩ := remains
    refine ⟨s,⟨i,hi,nonzero⟩,?_⟩
    by_cases small : (final.rows.filter (fun k => final.matrix k s != 0)).length ≤ 2
    · exact Or.inr (contractOddPairColumns_even_of_small_support (blockMatrix system.matrix B)
        (blockTarget system.target B) s small)
    · left
      change 3 ≤ (final.rows.filter (fun k => final.matrix k s != 0)).length
      omega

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
