import Proofs.KhovanovLowerCongruenceCertificate
import Proofs.BarNatanMarkovFiltration

/-! Decide the rational canonical filtration by exact elimination on the saturated lower system. -/

namespace Jones.Khovanov.RationalBarNatan

open TwoPowerCongruence

private def readCoefficients (values : List Int) (i : Fin n) : Int := values[i.val]?.getD 0

private theorem dot_on_nonzero_support (xs : List ι) (w v : ι → Int) :
    dot (xs.filter fun i => w i != 0) w v = dot xs w v := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases zero : w i = 0 <;> simp [zero,dot] at ih ⊢ <;> exact ih

/-- Replay a common-denominator certificate against the original lower system. -/
def checkCanonicalLowerRationalSolution (b : Braid) (cutoff m : Int) (numerators : List Int) : Bool :=
  let system := canonicalLowerSystem b cutoff
  let x := readCoefficients numerators
  let support := (List.finRange system.columnCount).filter fun s => x s != 0
  (m != 0) && (numerators.length == system.columnCount) &&
    (List.finRange system.rowCount).all fun i => dot support x (system.matrix i) == m * system.target i

private def checkCanonicalLowerFunctional (b : Braid) (cutoff : Int) (weights : List Int)
    (kills detects : Int → Bool) : Bool :=
  let system := canonicalLowerSystem b cutoff
  let w := readCoefficients weights
  let support := (List.finRange system.rowCount).filter fun i => w i != 0
  (weights.length == system.rowCount) && detects (dot support w system.target) &&
    (List.finRange system.columnCount).all fun s => kills (dot support w (fun i => system.matrix i s))

/-- Replay a separating functional against the original lower system. -/
def checkCanonicalLowerRationalObstruction (b : Braid) (cutoff : Int) (weights : List Int) : Bool :=
  checkCanonicalLowerFunctional b cutoff weights (· == 0) (· != 0)

/-- Check that a functional kills the columns and detects the target modulo two. -/
def checkCanonicalLowerBinaryObstruction (b : Braid) (cutoff : Int) (weights : List Int) : Bool :=
  checkCanonicalLowerFunctional b cutoff weights (fun value => value % 2 == 0) (fun value => value % 2 == 1)

private theorem lowerRationalSolution_of_check (b : Braid) (cutoff m : Int) (numerators : List Int)
    (accepted : checkCanonicalLowerRationalSolution b cutoff m numerators = true) :
    let system := canonicalLowerSystem b cutoff
    m ≠ 0 ∧ ∀ i, dot (List.finRange system.columnCount) (system.matrix i)
      (readCoefficients numerators) = m * system.target i := by
  simp only [checkCanonicalLowerRationalSolution,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    dot_on_nonzero_support,List.all_eq_true] at accepted
  refine ⟨accepted.1.1,fun i => ?_⟩
  rw [dot_comm]
  exact accepted.2 i (List.mem_finRange i)

theorem rationalCanonicalClassAbove_of_lowerRationalSolution (b : Braid) (knot : IsKnot b)
    (cutoff m : Int) (numerators : List Int)
    (accepted : checkCanonicalLowerRationalSolution b cutoff m numerators = true) :
    rationalCanonicalClassAbove b cutoff :=
  (rationalCanonicalClassAbove_iff_lower_solution b knot cutoff).mpr
    ⟨m,readCoefficients numerators,lowerRationalSolution_of_check b cutoff m numerators accepted⟩

theorem not_rationalCanonicalClassAbove_of_lowerRationalObstruction (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (weights : List Int)
    (accepted : checkCanonicalLowerRationalObstruction b cutoff weights = true) :
    ¬ rationalCanonicalClassAbove b cutoff := by
  rw [rationalCanonicalClassAbove_iff_lower_solution b knot cutoff]
  simp only [checkCanonicalLowerRationalObstruction,checkCanonicalLowerFunctional,
    Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    dot_on_nonzero_support,List.all_eq_true] at accepted
  exact CongruenceSystem.not_rationallySoluble_of_annihilator _ (readCoefficients weights)
    (fun s => accepted.2 s (List.mem_finRange s)) accepted.1.2

theorem not_binaryCanonicalClassAbove_of_lowerBinaryObstruction (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (weights : List Int)
    (accepted : checkCanonicalLowerBinaryObstruction b cutoff weights = true) :
    ¬ Reduction.canonicalClassAbove b cutoff := by
  intro above
  let system := canonicalLowerSystem b cutoff
  let w : Fin system.rowCount → Int := readCoefficients weights
  have modular := (canonicalAboveModTwoPower_one_iff b knot cutoff).mpr above
  have soluble := (canonicalLowerBoundaryModTwoPower_iff_lower_system b knot cutoff 1).mp
    ((canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff 0).mp modular)
  simp only [checkCanonicalLowerBinaryObstruction,checkCanonicalLowerFunctional,Bool.and_eq_true,beq_iff_eq,
    dot_on_nonzero_support,List.all_eq_true] at accepted
  have kills (s : Fin system.columnCount) : (2 : Int)^1 ∣
      dot (List.finRange system.rowCount) w (fun i => system.matrix i s) := by
    rw [Int.pow_one,Int.dvd_iff_emod_eq_zero]
    exact accepted.2 s (List.mem_finRange s)
  have divides := soluble_pairing_dvd 1 (List.finRange system.rowCount) system.matrix system.target soluble w kills
  rw [Int.pow_one,Int.dvd_iff_emod_eq_zero] at divides
  have detects : dot (List.finRange system.rowCount) w system.target % 2 = 1 := accepted.1.2
  omega

/-- A common odd denominator allows the exact solution to reduce modulo two. -/
theorem binaryCanonicalClassAbove_of_lowerOddSolution (b : Braid) (knot : IsKnot b)
    (cutoff m : Int) (numerators : List Int) (odd : m % 2 = 1)
    (accepted : checkCanonicalLowerRationalSolution b cutoff m numerators = true) :
    Reduction.canonicalClassAbove b cutoff := by
  let system := canonicalLowerSystem b cutoff
  have exactEq := (lowerRationalSolution_of_check b cutoff m numerators accepted).2
  have unbounded : threshold system.rowCount system.columnCount system.matrix system.target = none :=
    (threshold_none_iff ..).mpr ⟨m,readCoefficients numerators,odd,fun i _ => exactEq i⟩
  apply (canonicalAboveModTwoPower_one_iff b knot cutoff).mp
  apply (canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff 0).mpr
  apply (canonicalLowerBoundaryModTwoPower_iff_lower_system b knot cutoff 1).mpr
  exact (threshold_valid 1 ..).mpr (by rw [unbounded]; trivial)

/-- A solution with odd denominator at a positive cutoff certifies a nontrivial knot. -/
theorem not_isUnknot_of_lowerOddSolution (b : Braid) (knot : IsKnot b) (cutoff m : Int)
    (positive : 0 < cutoff) (numerators : List Int) (odd : m % 2 = 1)
    (accepted : checkCanonicalLowerRationalSolution b cutoff m numerators = true) : ¬ IsUnknot b := by
  apply Reduction.not_isUnknot_of_canonical_threshold (q := cutoff)
  intro same
  have le := same.mp (binaryCanonicalClassAbove_of_lowerOddSolution b knot cutoff m numerators odd accepted)
  omega

/-- A mod-two obstruction at a nonpositive cutoff certifies a nontrivial knot. -/
theorem not_isUnknot_of_lowerBinaryObstruction (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (nonpositive : cutoff ≤ 0) (weights : List Int)
    (accepted : checkCanonicalLowerBinaryObstruction b cutoff weights = true) : ¬ IsUnknot b :=
  Reduction.not_isUnknot_of_canonical_threshold fun same =>
    not_binaryCanonicalClassAbove_of_lowerBinaryObstruction b knot cutoff weights accepted (same.mpr nonpositive)

/-- Replay two supplied certificates to identify the rational canonical level. -/
theorem rationalCanonicalLevel_eq_of_lowerRationalCertificates (b : Braid) (knot : IsKnot b) (q m : Int)
    (numerators weights : List Int)
    (solution : checkCanonicalLowerRationalSolution b q m numerators = true)
    (obstruction : checkCanonicalLowerRationalObstruction b (q+1) weights = true) :
    rationalCanonicalLevel b knot = q := by
  have lower := (rationalCanonicalClassAbove_iff b knot q).mp
    (rationalCanonicalClassAbove_of_lowerRationalSolution b knot q m numerators solution)
  have higher := not_rationalCanonicalClassAbove_of_lowerRationalObstruction b knot (q+1) weights obstruction
  rw [rationalCanonicalClassAbove_iff b knot (q+1)] at higher
  omega

/-- Generate a certificate in the original state order for direct replay. -/
def solveCanonicalLowerRationalForReplay (b : Braid) (cutoff : Int) : Sum (Int × List Int) (List Int) :=
  let system := canonicalLowerSystem b cutoff
  match solveRational system.rowCount system.columnCount system.matrix system.target with
  | .inl (m,x) => .inl (m,List.ofFn x)
  | .inr w => .inr (List.ofFn w)

private theorem readCoefficients_ofFn (x : Fin n → Int) : readCoefficients (List.ofFn x) = x := by
  funext i
  simp only [readCoefficients,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem solveCanonicalLowerRationalForReplay_valid (b : Braid) (cutoff : Int) :
    match solveCanonicalLowerRationalForReplay b cutoff with
    | .inl (m,x) => checkCanonicalLowerRationalSolution b cutoff m x = true
    | .inr w => checkCanonicalLowerRationalObstruction b cutoff w = true := by
  let system := canonicalLowerSystem b cutoff
  have valid := solveRational_valid system.rowCount system.columnCount system.matrix system.target
  dsimp only [solveCanonicalLowerRationalForReplay]
  generalize solveRational system.rowCount system.columnCount system.matrix system.target = certificate at valid ⊢
  cases certificate with
  | inl pair =>
    obtain ⟨m,x⟩ := pair
    simp only [checkCanonicalLowerRationalSolution,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
      readCoefficients_ofFn,List.length_ofFn,dot_on_nonzero_support,List.all_eq_true]
    exact ⟨⟨valid.1,True.intro⟩,fun i hi => (dot_comm ..).trans (valid.2 i hi)⟩
  | inr w =>
    simp only [checkCanonicalLowerRationalObstruction,checkCanonicalLowerFunctional,Bool.and_eq_true,bne_iff_ne,
      beq_iff_eq,readCoefficients_ofFn,List.length_ofFn,dot_on_nonzero_support,List.all_eq_true]
    exact ⟨⟨True.intro,valid.2⟩,fun s _ => valid.1 s⟩

/-- The numerators and denominator of a rational lift, or a separating functional
on the rows of the saturated lower system. -/
def solveCanonicalLowerRational (b : Braid) (cutoff : Int) :
    let system := canonicalLowerSaturatedSystem b cutoff
    RationalCertificate system.rowCount system.columnCount :=
  let system := canonicalLowerSaturatedSystem b cutoff
  solveRational system.rowCount system.columnCount system.matrix system.target

theorem solveCanonicalLowerRational_valid (b : Braid) (cutoff : Int) :
    let system := canonicalLowerSaturatedSystem b cutoff
    RationalValid (List.finRange system.rowCount) system.matrix system.target
      (solveCanonicalLowerRational b cutoff) := by
  dsimp only [solveCanonicalLowerRational]
  exact solveRational_valid ..

/-- Decide whether the saturated system admits a rational canonical lift. -/
def checkCanonicalClassAboveRational (b : Braid) (cutoff : Int) : Bool :=
  match solveCanonicalLowerRational b cutoff with
  | .inl _ => true
  | .inr _ => false

theorem checkCanonicalClassAboveRational_iff (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    checkCanonicalClassAboveRational b cutoff = true ↔ rationalCanonicalClassAbove b cutoff := by
  rw [rationalCanonicalClassAbove_iff_saturated_lower_solution b knot cutoff]
  have valid := solveCanonicalLowerRational_valid b cutoff
  unfold checkCanonicalClassAboveRational
  cases computed : solveCanonicalLowerRational b cutoff with
  | inl pair =>
    obtain ⟨m,x⟩ := pair
    rw [computed] at valid
    exact iff_of_true rfl ⟨m,x,valid.1,fun i => valid.2 i (List.mem_finRange i)⟩
  | inr w =>
    rw [computed] at valid
    exact iff_of_false (by simp) (CongruenceSystem.not_rationallySoluble_of_annihilator _ w valid.1 valid.2)

/-- Two consecutive cutoff tests certify the rational canonical level. -/
theorem rationalCanonicalLevel_eq_iff_checks (b : Braid) (knot : IsKnot b) (q : Int) :
    rationalCanonicalLevel b knot = q ↔
      checkCanonicalClassAboveRational b q = true ∧ checkCanonicalClassAboveRational b (q+1) = false := by
  rw [Bool.eq_false_iff,ne_eq,checkCanonicalClassAboveRational_iff b knot q,
    checkCanonicalClassAboveRational_iff b knot (q+1),rationalCanonicalClassAbove_iff b knot q,
    rationalCanonicalClassAbove_iff b knot (q+1)]
  omega

end Jones.Khovanov.RationalBarNatan
