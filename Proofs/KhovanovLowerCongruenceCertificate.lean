import Proofs.KhovanovRankFiveUpperCongruence

/-! A finite certificate that the fixed canonical vector bounds
modulo a power of two in the lower filtration quotient. -/

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State states mem_states rows)
open IntegralIdempotents (canonicalVector tensor toMonomial)
open ResolutionComponents (closedComponents)
open BarNatanColoring (canonical)

private def canonicalVectorValue (word : BraidWord n) (t : State word) : Int :=
  if (List.finRange word.length).all (fun i => t.bits i == (canonical word).bits i) then
    tensor toMonomial (closedComponents (rows word t.bits)) (canonical word).color t.color
  else 0

private theorem canonicalVectorValue_eq (word : BraidWord n) (t : State word) :
    canonicalVectorValue word t = canonicalVector word t := by
  have on : ((List.finRange word.length).all fun i => t.bits i == (canonical word).bits i) = true ↔
      t.bits = (canonical word).bits := by
    rw [List.all_eq_true]
    exact ⟨fun h => funext (fun i => beq_iff_eq.mp (h i (List.mem_finRange i))),
      fun eq i _ => beq_iff_eq.mpr (congrFun eq i)⟩
  by_cases same : t.bits = (canonical word).bits
  · simp [canonicalVectorValue,canonicalVector,same]
  · have off := Bool.eq_false_iff.mpr (fun h => same (on.mp h))
    simp [canonicalVectorValue,canonicalVector,same,off]

/-- Ordering of the homological degree minus one coefficients in a
lower congruence certificate. -/
def canonicalLowerSources (b : Braid) (cutoff : Int) : List (State b.word) :=
  (states b.word).filter fun s => decide (s.bidegree.1 = -1 ∧ s.bidegree.2 < cutoff)

/-- Homological degree zero coordinates checked in the lower quotient. -/
def canonicalLowerTargets (b : Braid) (cutoff : Int) : List (State b.word) :=
  (states b.word).filter fun t => decide (t.bidegree.1 = 0 ∧ t.bidegree.2 < cutoff)

private theorem canonicalLowerSources_mem (b : Braid) (cutoff : Int) (s : State b.word) :
    s ∈ canonicalLowerSources b cutoff ↔ s.bidegree.1 = -1 ∧ s.bidegree.2 < cutoff := by
  simp [canonicalLowerSources,mem_states s]

private theorem canonicalLowerTargets_mem (b : Braid) (cutoff : Int) (t : State b.word) :
    t ∈ canonicalLowerTargets b cutoff ↔ t.bidegree.1 = 0 ∧ t.bidegree.2 < cutoff := by
  simp [canonicalLowerTargets,mem_states t]

private def readLowerCoefficients (b : Braid) (cutoff : Int) (coeffs : List Int) (s : State b.word) : Int :=
  if s ∈ canonicalLowerSources b cutoff then
    coeffs[(canonicalLowerSources b cutoff).idxOf s]?.getD 0
  else 0

/-- Check the coefficients of a lower-quotient boundary witness
modulo (2^j), using the signed integral braid differential. -/
def checkCanonicalLowerCongruence (b : Braid) (cutoff : Int) (j : Nat) (coeffs : List Int) : Bool :=
  (coeffs.length == (canonicalLowerSources b cutoff).length) &&
    (canonicalLowerTargets b cutoff).all fun t =>
      (canonicalVectorValue b.word t - integralSpecialization (readLowerCoefficients b cutoff coeffs) t) %
        (2 : Int)^j == 0

theorem canonicalLowerBoundaryModTwoPower_of_check (b : Braid) (cutoff : Int) (j : Nat) (coeffs : List Int)
    (accepted : checkCanonicalLowerCongruence b cutoff j coeffs = true) :
    canonicalLowerBoundaryModTwoPower b cutoff j := by
  have passes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2
  let w := readLowerCoefficients b cutoff coeffs
  have projected : projectHomological (-1) w = w := by
    funext s
    by_cases graded : s.bidegree.1 = -1
    · exact ite_eq_left graded
    · have off : s ∉ canonicalLowerSources b cutoff := fun mem =>
        graded ((canonicalLowerSources_mem b cutoff s).mp mem).1
      simp [projectHomological,graded,w,readLowerCoefficients,off]
  refine ⟨w,fun t low => ?_⟩
  by_cases degree : t.bidegree.1 = 0
  · have mem := (canonicalLowerTargets_mem b cutoff t).mpr ⟨degree,low⟩
    exact Int.dvd_iff_emod_eq_zero.mpr (by
      simpa only [canonicalVectorValue_eq,beq_iff_eq] using passes t mem)
  · have off : integralSpecialization w t = 0 := by
      conv => lhs; rw [← projected,integralSpecialization_projectHomological]
      exact ite_eq_right (fun h => degree (by simpa using h))
    rw [canonicalVector_eq_zero_off_degree_zero degree,off,Int.sub_zero]
    exact Int.dvd_zero _

theorem exists_checkCanonicalLowerCongruence_iff (b : Braid) (knot : IsKnot b) (cutoff : Int) (j : Nat) :
    (∃ coeffs, checkCanonicalLowerCongruence b cutoff j coeffs = true) ↔
      canonicalLowerBoundaryModTwoPower b cutoff j := by
  constructor
  · rintro ⟨coeffs,accepted⟩
    exact canonicalLowerBoundaryModTwoPower_of_check b cutoff j coeffs accepted
  · rintro ⟨w,congruence⟩
    let coeffs := (canonicalLowerSources b cutoff).map w
    let homogeneous := projectHomological (-1) w
    let low := projectBelow cutoff homogeneous
    have read : readLowerCoefficients b cutoff coeffs = low := by
      funext t
      by_cases source : t ∈ canonicalLowerSources b cutoff
      · obtain ⟨degree,below⟩ := (canonicalLowerSources_mem b cutoff t).mp source
        have index := List.idxOf_lt_length_of_mem source
        simp only [readLowerCoefficients,ite_eq_left source,coeffs,List.getElem?_map,
          List.getElem?_eq_getElem index,List.getElem_idxOf index,Option.map_some,Option.getD_some,
          low,projectBelow,below,ite_true,homogeneous,projectHomological,degree]
      · simp only [readLowerCoefficients,ite_eq_right source,low,projectBelow,homogeneous,projectHomological]
        by_cases below : t.bidegree.2 < cutoff
        · have outside : t.bidegree.1 ≠ -1 := fun same =>
            source ((canonicalLowerSources_mem b cutoff t).mpr ⟨same,below⟩)
          simp [below,outside]
        · simp [below]
    have agrees : ∀ t, t.bidegree.2 < cutoff → low t = homogeneous t :=
      fun _ high => ite_eq_left high
    refine ⟨coeffs,?_⟩
    unfold checkCanonicalLowerCongruence
    rw [Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    refine ⟨List.length_map _,fun t present => ?_⟩
    obtain ⟨degree,below⟩ := (canonicalLowerTargets_mem b cutoff t).mp present
    have projected : integralSpecialization homogeneous t = integralSpecialization w t := by
      rw [show homogeneous = projectHomological (-1) w from rfl,integralSpecialization_projectHomological]
      exact ite_eq_left (by simpa using degree)
    rw [canonicalVectorValue_eq,read,integralSpecialization_agrees_below b knot cutoff low homogeneous agrees t below,
      projected,beq_iff_eq]
    exact Int.dvd_iff_emod_eq_zero.mp (congruence t below)

open BasepointSaddle (sum_add_map sum_sub_map mul_sum_map)

private def integralBasis (s t : State word) : Int := if s == t then 1 else 0

private def lowerEvaluation (b : Braid) (cutoff : Int) (weights : List Int) (v : State b.word → Int) : Int :=
  let targets := canonicalLowerTargets b cutoff
  (targets.map fun t => v t * weights[(targets.idxOf t)]?.getD 0).sum

private theorem lowerEvaluation_add (b : Braid) (cutoff : Int) (weights : List Int)
    (u v : State b.word → Int) :
    lowerEvaluation b cutoff weights (fun t => u t + v t) =
      lowerEvaluation b cutoff weights u + lowerEvaluation b cutoff weights v := by
  simp only [lowerEvaluation,Int.add_mul,sum_add_map]

private theorem lowerEvaluation_scale (b : Braid) (cutoff : Int) (weights : List Int)
    (a : Int) (v : State b.word → Int) :
    lowerEvaluation b cutoff weights (fun t => a * v t) = a * lowerEvaluation b cutoff weights v := by
  simp only [lowerEvaluation,Int.mul_assoc,mul_sum_map]

private theorem integral_functional_columns (word : BraidWord n) (evaluate : (State word → Int) → Int)
    (linearAdd : ∀ u v, evaluate (fun t => u t + v t) = evaluate u + evaluate v)
    (linearScale : ∀ a v, evaluate (fun t => a * v t) = a * evaluate v) (w : State word → Int) :
    evaluate w = ((states word).map fun s => w s * evaluate (integralBasis s)).sum := by
  have expand : (fun t => ((states word).map fun s => w s * integralBasis s t).sum) = w := by
    funext t
    have read (s : State word) : w s * integralBasis s t = (if s == t then w s else 0) := by
      unfold integralBasis
      split <;> simp
    simpa only [read] using UnreducedCube.sum_delta_int (states word) (ConcreteCube.states_nodup word) t
      (mem_states t) w
  have sums (ls : List (State word)) :
      evaluate (fun t => (ls.map fun s => w s * integralBasis s t).sum) =
        (ls.map fun s => w s * evaluate (integralBasis s)).sum := by
    induction ls with
    | nil =>
      change evaluate (fun _ => 0) = 0
      simpa only [Int.zero_mul] using linearScale 0 w
    | cons s ls ih =>
      change evaluate (fun t => w s * integralBasis s t +
        (ls.map fun x => w x * integralBasis x t).sum) =
          w s * evaluate (integralBasis s) + (ls.map fun x => w x * evaluate (integralBasis x)).sum
      rw [linearAdd,linearScale,ih]
  exact (congrArg evaluate expand).symm.trans (sums (states word))

private theorem sum_dvd_of_terms (l : List α) (m : Int) (f : α → Int)
    (terms : ∀ x ∈ l, m ∣ f x) : m ∣ (l.map f).sum := by
  induction l with
  | nil => exact Int.dvd_zero _
  | cons x l ih =>
    exact Int.dvd_add (terms x List.mem_cons_self) (ih (fun s hs => terms s (List.mem_cons_of_mem _ hs)))

/-- A row of weights that annihilates each boundary column but detects
the canonical vector certifies failure of the lower congruence. -/
def checkCanonicalLowerCongruenceObstruction (b : Braid) (cutoff : Int) (j : Nat) (weights : List Int) : Bool :=
  let eval := lowerEvaluation b cutoff weights
  let m := (2 : Int)^j
  (weights.length == (canonicalLowerTargets b cutoff).length) &&
    ((canonicalLowerSources b cutoff).all fun s => eval (integralSpecialization (integralBasis s)) % m == 0) &&
    !(eval (canonicalVectorValue b.word) % m == 0)

theorem not_canonicalLowerBoundaryModTwoPower_of_check (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) (weights : List Int)
    (accepted : checkCanonicalLowerCongruenceObstruction b cutoff j weights = true) :
    ¬ canonicalLowerBoundaryModTwoPower b cutoff j := by
  intro existsBoundary
  obtain ⟨coeffs,positive⟩ := (exists_checkCanonicalLowerCongruence_iff b knot cutoff j).mpr existsBoundary
  unfold checkCanonicalLowerCongruenceObstruction at accepted
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨⟨_,columns⟩,detects⟩ := accepted
  let w := readLowerCoefficients b cutoff coeffs
  let eval := lowerEvaluation b cutoff weights
  have cols := integral_functional_columns b.word (fun v => eval (integralSpecialization v))
    (fun u v => by rw [integralSpecialization_add]; exact lowerEvaluation_add _ _ _ _ _)
    (fun a v => by rw [integralSpecialization_scale]; exact lowerEvaluation_scale _ _ _ _ _)
    w
  have boundaryDvd : (2 : Int)^j ∣ eval (integralSpecialization w) := by
    rw [cols]
    apply sum_dvd_of_terms
    intro s _
    by_cases source : s ∈ canonicalLowerSources b cutoff
    · exact Int.dvd_mul_of_dvd_right
        (Int.dvd_iff_emod_eq_zero.mpr (beq_iff_eq.mp (List.all_eq_true.mp columns s source)))
    · have off : w s = 0 := by simp [w,readLowerCoefficients,source]
      rw [off,Int.zero_mul]
      exact Int.dvd_zero _
  have checkDvd (t : State b.word) (member : t ∈ canonicalLowerTargets b cutoff) :
      (2 : Int)^j ∣ canonicalVectorValue b.word t - integralSpecialization w t :=
    Int.dvd_iff_emod_eq_zero.mpr (beq_iff_eq.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp positive).2 t member))
  have differenceDvd : (2 : Int)^j ∣ eval (canonicalVectorValue b.word) - eval (integralSpecialization w) := by
    simp only [eval,lowerEvaluation,← sum_sub_map,← Int.sub_mul]
    exact sum_dvd_of_terms _ _ _ (fun t ht => Int.dvd_mul_of_dvd_left (checkDvd t ht))
  have canonicalDvd := Int.dvd_add differenceDvd boundaryDvd
  rw [Int.sub_add_cancel] at canonicalDvd
  have detectedTrue : (eval (canonicalVectorValue b.word) % (2 : Int)^j == 0) = true :=
    beq_iff_eq.mpr (Int.dvd_iff_emod_eq_zero.mp canonicalDvd)
  change (!(eval (canonicalVectorValue b.word) % (2 : Int)^j == 0)) = true at detects
  rw [detectedTrue] at detects
  exact Bool.false_ne_true detects

theorem exists_checkCanonicalLowerCongruence_modTwo_iff (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    (∃ coeffs, checkCanonicalLowerCongruence b cutoff 1 coeffs = true) ↔ Reduction.canonicalClassAbove b cutoff :=
  (exists_checkCanonicalLowerCongruence_iff b knot cutoff 1).trans
    ((canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff 0).symm.trans
      (canonicalAboveModTwoPower_one_iff b knot cutoff))

/-- At the positive scalar discrepancy, the largest modulus admitting
a lower-boundary certificate equals the order of the cyclic
two-primary group in the upper cut. -/
theorem positive_upper_lower_congruence_certificate_profile (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ (k : Nat) (g : State b.word → Int),
      IntegralUpperCycleInDegree 2 1 g ∧
      (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^(k+1) ∣ m) ∧
      ∀ j, (∃ coeffs, checkCanonicalLowerCongruence b 2 j coeffs = true) ↔ j ≤ k+1 := by
  obtain ⟨k,g,cycle,period,profile⟩ :=
    positive_upper_canonical_lower_congruence_profile b knot unit table ten binary rational
  exact ⟨k,g,cycle,period,fun j => (exists_checkCanonicalLowerCongruence_iff b knot 2 j).trans (profile j)⟩

/-- A mod-four obstruction for the exceptional lower quotient
forces the two-primary upper group to have order two. -/
theorem positive_upper_order_two_of_modFour_obstruction (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) (weights : List Int)
    (obstruction : checkCanonicalLowerCongruenceObstruction b 2 2 weights = true) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨k,g,cycle,period,profile⟩ :=
    positive_upper_canonical_lower_congruence_profile b knot unit table ten binary rational
  have absent := not_canonicalLowerBoundaryModTwoPower_of_check b knot 2 2 weights obstruction
  have kZero : k = 0 := by
    apply Classical.byContradiction
    intro nonzero
    exact absent ((profile 2).mpr (by omega))
  exact ⟨g,cycle,by simpa only [kZero,Int.pow_succ,Int.pow_zero,Int.one_mul] using period⟩

end Jones.Khovanov.RationalBarNatan
