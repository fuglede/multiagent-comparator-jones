import Proofs.KhovanovRankFiveUpperCongruence
import Proofs.TwoPowerCongruenceSaturation
import Proofs.KhovanovCanonicalIncomingSigns
import Proofs.KhovanovStatesAtDegree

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

private theorem readLowerCoefficients_map (b : Braid) (cutoff : Int) (w : State b.word → Int) :
    readLowerCoefficients b cutoff ((canonicalLowerSources b cutoff).map w) =
      projectBelow cutoff (projectHomological (-1) w) := by
  funext t
  by_cases source : t ∈ canonicalLowerSources b cutoff
  · obtain ⟨degree,below⟩ := (canonicalLowerSources_mem b cutoff t).mp source
    have index := List.idxOf_lt_length_of_mem source
    simp only [readLowerCoefficients,ite_eq_left source,List.getElem?_map,
      List.getElem?_eq_getElem index,List.getElem_idxOf index,Option.map_some,Option.getD_some,
      projectBelow,below,ite_true,projectHomological,degree]
  · simp only [readLowerCoefficients,ite_eq_right source,projectBelow,projectHomological]
    by_cases below : t.bidegree.2 < cutoff
    · have outside : t.bidegree.1 ≠ -1 := fun same =>
        source ((canonicalLowerSources_mem b cutoff t).mpr ⟨same,below⟩)
      simp [below,outside]
    · simp [below]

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
    have read : readLowerCoefficients b cutoff coeffs = low := readLowerCoefficients_map b cutoff w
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

private theorem integral_functional_sum (word : BraidWord n) (evaluate : (State word → Int) → Int)
    (linearAdd : ∀ u v, evaluate (fun t => u t + v t) = evaluate u + evaluate v)
    (linearScale : ∀ a v, evaluate (fun t => a * v t) = a * evaluate v) (w : State word → Int)
    (ls : List (State word)) :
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
  exact (congrArg evaluate expand).symm.trans (integral_functional_sum word evaluate linearAdd linearScale w _)

theorem sum_dvd_of_terms (l : List α) (m : Int) (f : α → Int)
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

/-- A functional supported in quantum degrees strictly below the cutoff. -/
def integralSupportedBelow {n : Nat} {word : BraidWord n} (cutoff : Int) (a : State word → Int) : Prop :=
  ∀ t, cutoff ≤ t.bidegree.2 → a t = 0

private theorem lowerEvaluation_off_source (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (weights : List Int) (s : State b.word) (off : s ∉ canonicalLowerSources b cutoff) :
    lowerEvaluation b cutoff weights (integralSpecialization (integralBasis s)) = 0 := by
  have zero (t : State b.word) (ht : t ∈ canonicalLowerTargets b cutoff) :
      integralSpecialization (integralBasis s) t = 0 := by
    obtain ⟨degt,below⟩ := (canonicalLowerTargets_mem b cutoff t).mp ht
    by_cases degs : s.bidegree.1 = -1
    · have high : cutoff ≤ s.bidegree.2 := by
        apply Int.le_of_not_gt
        intro low
        exact off ((canonicalLowerSources_mem b cutoff s).mpr ⟨degs,low⟩)
      exact integral_preserves_quantum b knot cutoff (integralBasis s) (by
        intro u hu
        have different : s ≠ u := fun eq => by
          have ge := eq ▸ high
          omega
        simp [integralBasis,different]) t below
    · have proj : projectHomological (-1) (integralBasis s) = fun _ => 0 := by
        funext u
        by_cases same : s = u
        · subst u
          simp [projectHomological,degs]
        · simp [projectHomological,integralBasis,same]
      have h := congrFun (integralSpecialization_projectHomological (-1) (integralBasis s)) t
      rw [proj,integralSpecialization_zero] at h
      simpa only [projectHomological,show (-1 : Int) + 1 = 0 by decide,degt,ite_true] using h.symm
  unfold lowerEvaluation
  rw [← UnreducedCube.sum_const_zero (canonicalLowerTargets b cutoff)]
  apply congrArg List.sum
  exact List.map_congr_left (fun t ht => by rw [zero t ht,Int.zero_mul])

private theorem lowerEvaluation_eq_dot (b : Braid) (cutoff : Int) (weights : List Int)
    (v : State b.word → Int) :
    lowerEvaluation b cutoff weights v = TwoPowerCongruence.dot (states b.word) v
      (fun t => if t ∈ canonicalLowerTargets b cutoff then
        weights[(canonicalLowerTargets b cutoff).idxOf t]?.getD 0 else 0) := by
  let ts := canonicalLowerTargets b cutoff
  let keep (t : State b.word) : Bool := decide (t.bidegree.1 = 0 ∧ t.bidegree.2 < cutoff)
  let value (t : State b.word) := weights[ts.idxOf t]?.getD 0
  have sum_filter (ls : List (State b.word)) :
      ((ls.filter keep).map fun t => v t * value t).sum =
        (ls.map fun t => v t * (if keep t then value t else 0)).sum := by
    induction ls with
    | nil => rfl
    | cons t ls ih =>
      cases h : keep t <;> simp [h,ih]
  change ((states b.word |>.filter keep).map fun t => v t * value t).sum = _
  rw [sum_filter]
  unfold TwoPowerCongruence.dot
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have mem : keep t = true ↔ t ∈ ts := by
    simpa [keep,ts] using (canonicalLowerTargets_mem b cutoff t).symm
  simp only [mem,value,ts]

private theorem lowerFunctional_of_check (b : Braid) (knot : IsKnot b) (cutoff : Int) (j : Nat)
    (weights : List Int) (checked : checkCanonicalLowerCongruenceObstruction b cutoff j weights = true) :
    ∃ a : State b.word → Int, integralSupportedBelow cutoff a ∧
      (∀ v, (2 : Int)^j ∣ TwoPowerCongruence.dot (states b.word) (integralSpecialization v) a) ∧
      ¬ (2 : Int)^j ∣ TwoPowerCongruence.dot (states b.word) (canonicalVector b.word) a := by
  unfold checkCanonicalLowerCongruenceObstruction at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨_,columns⟩,detects⟩ := checked
  let ts := canonicalLowerTargets b cutoff
  let a (t : State b.word) := if t ∈ ts then weights[ts.idxOf t]?.getD 0 else 0
  have evaluation (v : State b.word → Int) :
      lowerEvaluation b cutoff weights v = TwoPowerCongruence.dot (states b.word) v a :=
    lowerEvaluation_eq_dot b cutoff weights v
  refine ⟨a,fun t high => ?_,fun v => ?_,fun dvd => ?_⟩
  · have off : t ∉ ts := fun member => Int.not_lt_of_ge high ((canonicalLowerTargets_mem b cutoff t).mp member).2
    exact ite_eq_right off
  · rw [← evaluation]
    let eval := lowerEvaluation b cutoff weights
    change (2 : Int)^j ∣ eval (integralSpecialization v)
    rw [integral_functional_columns b.word (fun v => eval (integralSpecialization v))
      (fun u v => by rw [integralSpecialization_add]; exact lowerEvaluation_add _ _ _ _ _)
      (fun a v => by rw [integralSpecialization_scale]; exact lowerEvaluation_scale _ _ _ _ _) v]
    apply sum_dvd_of_terms
    intro s _
    apply Int.dvd_mul_of_dvd_right
    by_cases mem : s ∈ canonicalLowerSources b cutoff
    · exact Int.dvd_iff_emod_eq_zero.mpr (beq_iff_eq.mp (List.all_eq_true.mp columns s mem))
    · change (2 : Int)^j ∣ lowerEvaluation b cutoff weights (integralSpecialization (integralBasis s))
      rw [lowerEvaluation_off_source b knot cutoff weights s mem]
      exact Int.dvd_zero _
  · rw [← evaluation,← show canonicalVectorValue b.word = canonicalVector b.word from
      funext (canonicalVectorValue_eq b.word)] at dvd
    have zero := Int.dvd_iff_emod_eq_zero.mp dvd
    change (!(lowerEvaluation b cutoff weights (canonicalVectorValue b.word) % (2 : Int)^j == 0)) = true at detects
    simp [zero] at detects

private theorem no_lowerBoundary_of_functional (b : Braid) (cutoff : Int) (j : Nat)
    {a : State b.word → Int} (below : integralSupportedBelow cutoff a)
    (kills : ∀ v, (2 : Int)^j ∣ TwoPowerCongruence.dot (states b.word) (integralSpecialization v) a)
    (detects : ¬ (2 : Int)^j ∣ TwoPowerCongruence.dot (states b.word) (canonicalVector b.word) a) :
    ¬ canonicalLowerBoundaryModTwoPower b cutoff j := by
  rintro ⟨w,congruent⟩
  have difference : (2 : Int)^j ∣
      TwoPowerCongruence.dot (states b.word) (canonicalVector b.word) a -
        TwoPowerCongruence.dot (states b.word) (integralSpecialization w) a := by
    simp only [TwoPowerCongruence.dot,← sum_sub_map,← Int.sub_mul]
    apply sum_dvd_of_terms
    intro t _
    by_cases ht : t.bidegree.2 < cutoff
    · exact Int.dvd_mul_of_dvd_left (congruent t ht)
    · rw [below t (Int.le_of_not_gt ht),Int.mul_zero]
      exact Int.dvd_zero _
  exact detects (by simpa only [Int.sub_add_cancel] using Int.dvd_add difference (kills w))

theorem not_canonicalLowerBoundaryModTwoPower_of_check (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) (weights : List Int)
    (accepted : checkCanonicalLowerCongruenceObstruction b cutoff j weights = true) :
    ¬ canonicalLowerBoundaryModTwoPower b cutoff j := by
  obtain ⟨a,below,kills,detects⟩ := lowerFunctional_of_check b knot cutoff j weights accepted
  exact no_lowerBoundary_of_functional b cutoff j below kills detects

private def coordinates (xs : List α) : Fin xs.length → α :=
  let values := xs.toArray
  fun i => values[i.val]'(by simpa only [values,List.size_toArray] using i.isLt)

private theorem coordinates_eq (xs : List α) (i : Fin xs.length) :
    coordinates xs i = xs[i.val] := by simp [coordinates]

private theorem readCoordinate {xs : List α} [BEq α] [LawfulBEq α] (nd : xs.Nodup)
    (v : Fin xs.length → Int) (i : Fin xs.length) :
    (List.ofFn v)[xs.idxOf (coordinates xs i)]?.getD 0 = v i := by
  rw [coordinates_eq,nd.idxOf_getElem _ i.isLt,List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

private theorem sum_coordinates (xs : List α) (f : α → Int) :
    ((List.finRange xs.length).map fun i => f (coordinates xs i)).sum = (xs.map f).sum := by
  change (List.map (fun i => f (coordinates xs i)) (List.ofFn id)).sum = _
  rw [List.map_ofFn]
  conv => rhs; rw [← List.ofFn_getElem (xs := xs),List.map_ofFn]
  simp only [Function.comp_def,id,coordinates_eq]

private theorem coordinate_present (xs : List α) (i : Fin xs.length) : coordinates xs i ∈ xs := by
  rw [coordinates_eq]
  exact List.getElem_mem i.isLt

private theorem coordinates_injective [BEq α] [LawfulBEq α] {xs : List α} (distinct : xs.Nodup)
    {i j : Fin xs.length} (same : coordinates xs i = coordinates xs j) : i = j := by
  have indices := congrArg xs.idxOf same
  simp only [coordinates_eq,distinct.idxOf_getElem] at indices
  exact Fin.ext indices

private theorem coordinate_exists (xs : List α) {v : α} (member : v ∈ xs) :
    ∃ i, coordinates xs i = v := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
  exact ⟨⟨i,hi⟩,(coordinates_eq ..).trans eq⟩

private abbrev lowerMatrix (b : Braid) (cutoff : Int) :
    Fin (canonicalLowerTargets b cutoff).length → Fin (canonicalLowerSources b cutoff).length → Int :=
  let target := coordinates (canonicalLowerTargets b cutoff)
  let source := coordinates (canonicalLowerSources b cutoff)
  fun i s => integralSpecialization (integralBasis (source s)) (target i)

private abbrev lowerTarget (b : Braid) (cutoff : Int) :
    Fin (canonicalLowerTargets b cutoff).length → Int :=
  let target := coordinates (canonicalLowerTargets b cutoff)
  fun i => canonicalVectorValue b.word (target i)

private def lowerSaddleMatrix (b : Braid) (cutoff : Int) :
    Fin (canonicalLowerTargets b cutoff).length → Fin (canonicalLowerSources b cutoff).length → Int :=
  let target := coordinates (canonicalLowerTargets b cutoff)
  let source := coordinates (canonicalLowerSources b cutoff)
  fun i s => IntegralIdempotents.integralSpecializationBasisEntry (source s) (target i)

private theorem lowerSaddleMatrix_eq (b : Braid) (cutoff : Int) :
    lowerSaddleMatrix b cutoff = lowerMatrix b cutoff := by
  funext i s
  exact IntegralIdempotents.integralSpecializationBasisEntry_eq _ _

/-- Compute a list accepted by the boundary checker (left) or by the
obstruction checker (right). Both lists use the order of the braid states
specified by the corresponding checker. -/
def solveCanonicalLowerCongruence (b : Braid) (cutoff : Int) (j : Nat) : Sum (List Int) (List Int) :=
  match TwoPowerCongruence.solve j _ _ (lowerMatrix b cutoff) (lowerTarget b cutoff) with
  | .inl x => .inl (List.ofFn x)
  | .inr w => .inr (List.ofFn w)

private theorem lowerMatrix_apply (b : Braid) (cutoff : Int)
    (x : Fin (canonicalLowerSources b cutoff).length → Int) (i : Fin (canonicalLowerTargets b cutoff).length) :
    integralSpecialization (readLowerCoefficients b cutoff (List.ofFn x)) (coordinates (canonicalLowerTargets b cutoff) i) =
      TwoPowerCongruence.dot (List.finRange _) (lowerMatrix b cutoff i) x := by
  let src := canonicalLowerSources b cutoff
  let w := readLowerCoefficients b cutoff (List.ofFn x)
  let target := coordinates (canonicalLowerTargets b cutoff) i
  have nd : src.Nodup := (ConcreteCube.states_nodup b.word).filter _
  have expand : (fun t => (src.map fun s => w s * integralBasis s t).sum) = w := by
    funext t
    have read (s : State b.word) : w s * integralBasis s t = (if s == t then w s else 0) := by
      unfold integralBasis
      split <;> simp
    simp only [read]
    by_cases mem : t ∈ src
    · exact UnreducedCube.sum_delta_int src nd t mem w
    · rw [List.map_congr_left (g := fun _ => 0) (fun s present => by
        have ne : s ≠ t := fun eq => mem (eq ▸ present)
        simp [ne]),List.map_const',List.sum_replicate_int,Int.mul_zero]
      simp [w,readLowerCoefficients,show t ∉ canonicalLowerSources b cutoff from mem]
  let eval (v : State b.word → Int) := integralSpecialization v target
  have cols := integral_functional_sum b.word eval
    (fun u v => congrFun (integralSpecialization_add u v) target)
    (fun a v => congrFun (integralSpecialization_scale a v) target) w src
  rw [expand] at cols
  change eval w = _
  rw [cols,← sum_coordinates src]
  unfold TwoPowerCongruence.dot
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  have read : w (coordinates src s) = x s := by
    unfold w readLowerCoefficients
    rw [ite_eq_left (coordinate_present src s)]
    exact readCoordinate nd x s
  rw [read,Int.mul_comm]

private theorem lowerEvaluation_dot (b : Braid) (cutoff : Int)
    (w : Fin (canonicalLowerTargets b cutoff).length → Int) (v : State b.word → Int) :
    lowerEvaluation b cutoff (List.ofFn w) v =
      TwoPowerCongruence.dot (List.finRange _) w (fun i => v (coordinates (canonicalLowerTargets b cutoff) i)) := by
  let ts := canonicalLowerTargets b cutoff
  have nd : ts.Nodup := (ConcreteCube.states_nodup b.word).filter _
  unfold lowerEvaluation
  rw [← sum_coordinates ts]
  unfold TwoPowerCongruence.dot
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [readCoordinate nd w i,Int.mul_comm]

/-- Every computed certificate passes its corresponding independent checker. -/
theorem solveCanonicalLowerCongruence_valid (b : Braid) (cutoff : Int) (j : Nat) :
    match solveCanonicalLowerCongruence b cutoff j with
    | .inl x => checkCanonicalLowerCongruence b cutoff j x = true
    | .inr w => checkCanonicalLowerCongruenceObstruction b cutoff j w = true := by
  have valid := TwoPowerCongruence.solve_valid j _ _ (lowerMatrix b cutoff) (lowerTarget b cutoff)
  unfold solveCanonicalLowerCongruence
  cases hx : TwoPowerCongruence.solve j _ _ (lowerMatrix b cutoff) (lowerTarget b cutoff) with
  | inl x =>
    rw [hx] at valid
    change checkCanonicalLowerCongruence b cutoff j (List.ofFn x) = true
    unfold checkCanonicalLowerCongruence
    rw [Bool.and_eq_true,beq_iff_eq,List.length_ofFn,List.all_eq_true]
    refine ⟨rfl,fun t present => ?_⟩
    obtain ⟨i,rfl⟩ := coordinate_exists _ present
    rw [lowerMatrix_apply,beq_iff_eq]
    exact Int.dvd_iff_emod_eq_zero.mp (valid i (List.mem_finRange i))
  | inr w =>
    rw [hx] at valid
    unfold checkCanonicalLowerCongruenceObstruction
    simp only [Bool.and_eq_true,beq_iff_eq,List.length_ofFn,List.all_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne]
    refine ⟨⟨True.intro,fun s present => ?_⟩,?_⟩
    · obtain ⟨i,rfl⟩ := coordinate_exists _ present
      rw [lowerEvaluation_dot]
      exact Int.dvd_iff_emod_eq_zero.mp (valid.1 i)
    · rw [lowerEvaluation_dot]
      exact fun eq => valid.2 (Int.dvd_iff_emod_eq_zero.mpr eq)

theorem canonicalLowerBoundaryModTwoPower_iff_solver (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) :
    canonicalLowerBoundaryModTwoPower b cutoff j ↔
      (solveCanonicalLowerCongruence b cutoff j).isLeft = true := by
  have valid := solveCanonicalLowerCongruence_valid b cutoff j
  cases result : solveCanonicalLowerCongruence b cutoff j with
  | inl x =>
    rw [result] at valid
    simp [canonicalLowerBoundaryModTwoPower_of_check b cutoff j x valid]
  | inr w =>
    rw [result] at valid
    simp [not_canonicalLowerBoundaryModTwoPower_of_check b knot cutoff j w valid]

/-- A failed lower congruence is equivalent to a separating
coordinate functional supported in the lower quotient. -/
theorem not_canonicalLowerBoundaryModTwoPower_iff_functional (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) :
    ¬ canonicalLowerBoundaryModTwoPower b cutoff j ↔
      ∃ a : State b.word → Int, integralSupportedBelow cutoff a ∧
        (∀ v, (2 : Int)^j ∣ TwoPowerCongruence.dot (states b.word) (integralSpecialization v) a) ∧
        ¬ (2 : Int)^j ∣ TwoPowerCongruence.dot (states b.word) (canonicalVector b.word) a := by
  constructor
  · intro fails
    have valid := solveCanonicalLowerCongruence_valid b cutoff j
    cases decision : solveCanonicalLowerCongruence b cutoff j with
    | inl x =>
      rw [decision] at valid
      exact (fails (canonicalLowerBoundaryModTwoPower_of_check b cutoff j x valid)).elim
    | inr w =>
      rw [decision] at valid
      exact lowerFunctional_of_check b knot cutoff j w valid
  · rintro ⟨a,below,kills,detects⟩
    exact no_lowerBoundary_of_functional b cutoff j below kills detects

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

/-- The output of the solver at cutoff two determines the exponent
of the positive exceptional upper cut. -/
theorem positive_upper_lower_congruence_solver_profile (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ (k : Nat) (g : State b.word → Int),
      IntegralUpperCycleInDegree 2 1 g ∧
      (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^(k+1) ∣ m) ∧
      ∀ j, (solveCanonicalLowerCongruence b 2 j).isLeft = true ↔ j ≤ k+1 := by
  obtain ⟨k,g,cycle,period,profile⟩ :=
    positive_upper_canonical_lower_congruence_profile b knot unit table ten binary rational
  exact ⟨k,g,cycle,period,fun j => (canonicalLowerBoundaryModTwoPower_iff_solver b knot 2 j).symm.trans (profile j)⟩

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

/-- Compute the greatest exponent admitting a boundary in the lower
quantum quotient. An absent value means all exponents are admitted. -/
def canonicalLowerCongruenceThreshold (b : Braid) (cutoff : Int) : Option Nat :=
  TwoPowerCongruence.threshold _ _ (lowerMatrix b cutoff) (lowerTarget b cutoff)

private theorem lowerMatrix_unit (b : Braid) (cutoff : Int)
    (i : Fin (canonicalLowerTargets b cutoff).length) (s : Fin (canonicalLowerSources b cutoff).length) :
    (lowerMatrix b cutoff i s).natAbs ≤ 1 :=
  IntegralIdempotents.integralSpecialization_basis_unit _ _

private theorem lowerTarget_unit (b : Braid) (cutoff : Int) (i : Fin (canonicalLowerTargets b cutoff).length) :
    (lowerTarget b cutoff i).natAbs ≤ 1 := by
  change (canonicalVectorValue b.word _).natAbs ≤ 1
  rw [canonicalVectorValue_eq]
  exact IntegralIdempotents.canonicalVector_unit b.word _

/-- A finite lower threshold is bounded in terms of the number of
degree-minus-one states below the cutoff. -/
theorem canonicalLowerCongruenceThreshold_exponent_bound (b : Braid) (cutoff : Int) (e : Nat)
    (finite : canonicalLowerCongruenceThreshold b cutoff = some e) :
    e+1 ≤ 2^(canonicalLowerSources b cutoff).length := by
  have bound := TwoPowerCongruence.threshold_exponent_bound (lowerMatrix b cutoff) (lowerTarget b cutoff)
    0 e (fun i => ⟨lowerTarget_unit b cutoff i,lowerMatrix_unit b cutoff i⟩) finite
  simpa only [Nat.zero_add,Nat.mul_one] using bound

/-- A modulus of at least four, followed by failure at a higher
power of two, requires a lower target with two distinct sources. -/
theorem canonicalLowerCongruenceThreshold_has_overlapping_sources (b : Braid) (cutoff : Int) (e : Nat)
    (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (atLeast : 2 ≤ e) :
    ∃ t ∈ canonicalLowerTargets b cutoff, ∃ s ∈ canonicalLowerSources b cutoff,
      ∃ u ∈ canonicalLowerSources b cutoff, s ≠ u ∧
        integralSpecialization (fun v => if s == v then 1 else 0) t ≠ 0 ∧
        integralSpecialization (fun v => if u == v then 1 else 0) t ≠ 0 := by
  obtain ⟨i,s,u,distinct,first,second⟩ := TwoPowerCongruence.exists_overlapping_row_of_threshold_at_least_two
    (lowerMatrix b cutoff) (lowerTarget b cutoff) e finite atLeast
    (fun i s => by have h := lowerMatrix_unit b cutoff i s; omega)
    (fun i => by have h := lowerTarget_unit b cutoff i; omega)
  let src := canonicalLowerSources b cutoff
  let tgt := canonicalLowerTargets b cutoff
  refine ⟨coordinates tgt i, coordinate_present tgt i, coordinates src s, coordinate_present src s,
    coordinates src u, coordinate_present src u, ?_, first, second⟩
  intro same
  have nd : src.Nodup := (ConcreteCube.states_nodup b.word).filter _
  have indices := congrArg (fun x => src.idxOf x) same
  simp only [coordinates_eq,nd.idxOf_getElem] at indices
  exact distinct (Fin.ext indices)

/-- Check whether each lower target receives a nonzero signed
coefficient from at most one lower source. -/
def checkCanonicalLowerSingleSourceRows (b : Braid) (cutoff : Int) : Bool :=
  let sources := canonicalLowerSources b cutoff
  (canonicalLowerTargets b cutoff).all fun t =>
    decide ((sources.filter fun s => integralSpecialization (integralBasis s) t != 0).length ≤ 1)

private theorem eq_of_mem_of_length_le_one {xs : List α} (small : xs.length ≤ 1)
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) : x = y := by
  have positive := List.length_pos_of_mem hx
  obtain ⟨v,one⟩ := List.length_eq_one_iff.mp (by omega : xs.length = 1)
  exact (List.mem_singleton.mp (one ▸ hx)).trans (List.mem_singleton.mp (one ▸ hy)).symm

private theorem canonicalLower_no_overlap_of_single_source_rows (b : Braid) (cutoff : Int)
    (checked : checkCanonicalLowerSingleSourceRows b cutoff = true) :
    ∀ t ∈ canonicalLowerTargets b cutoff, ∀ s ∈ canonicalLowerSources b cutoff,
      ∀ u ∈ canonicalLowerSources b cutoff, integralSpecialization (integralBasis s) t ≠ 0 →
        integralSpecialization (integralBasis u) t ≠ 0 → s = u := by
  intro t ht s hs u hu first second
  let row := (canonicalLowerSources b cutoff).filter fun s => integralSpecialization (integralBasis s) t != 0
  have card : row.length ≤ 1 := of_decide_eq_true (List.all_eq_true.mp checked t ht)
  have present (v : State b.word) (hv : v ∈ canonicalLowerSources b cutoff)
      (noZero : integralSpecialization (integralBasis v) t ≠ 0) : v ∈ row :=
    List.mem_filter.mpr ⟨hv,by simpa using noZero⟩
  exact eq_of_mem_of_length_le_one card (present s hs first) (present u hu second)

/-- Compute the lower threshold by solving each support component
that meets a nonzero canonical coordinate. -/
def canonicalLowerCongruenceThresholdByComponents (b : Braid) (cutoff : Int) : Option Nat :=
  TwoPowerCongruence.componentThreshold (lowerMatrix b cutoff) (lowerTarget b cutoff)

theorem canonicalLowerCongruenceThresholdByComponents_eq (b : Braid) (cutoff : Int) :
    canonicalLowerCongruenceThresholdByComponents b cutoff = canonicalLowerCongruenceThreshold b cutoff :=
  TwoPowerCongruence.componentThreshold_eq_threshold (lowerMatrix b cutoff) (lowerTarget b cutoff)

/-- Compute the threshold by removing unit leaf pivots and solving
the remaining active components. -/
def canonicalLowerCongruenceThresholdPruned (b : Braid) (cutoff : Int) : Option Nat :=
  TwoPowerCongruence.prunedThreshold (lowerMatrix b cutoff) (lowerTarget b cutoff)

theorem canonicalLowerCongruenceThresholdPruned_eq (b : Braid) (cutoff : Int) :
    canonicalLowerCongruenceThresholdPruned b cutoff = canonicalLowerCongruenceThreshold b cutoff :=
  TwoPowerCongruence.prunedThreshold_eq_threshold (lowerMatrix b cutoff) (lowerTarget b cutoff)

/-- Compute the lower threshold with direct saddle entries, unit-leaf
pruning, and collapse of signed pair relations. -/
def canonicalLowerCongruenceThresholdBySignedPairs (b : Braid) (cutoff : Int) : Option Nat :=
  TwoPowerCongruence.prunedSignedPairCollapseThreshold (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

theorem canonicalLowerCongruenceThresholdBySignedPairs_eq (b : Braid) (cutoff : Int) :
    canonicalLowerCongruenceThresholdBySignedPairs b cutoff = canonicalLowerCongruenceThreshold b cutoff := by
  simp only [canonicalLowerCongruenceThresholdBySignedPairs,lowerSaddleMatrix_eq]
  exact TwoPowerCongruence.prunedSignedPairCollapseThreshold_eq_threshold
    (lowerMatrix b cutoff) (lowerTarget b cutoff) (lowerMatrix_unit b cutoff)

/-- Compute the threshold by unit-leaf pruning and combining signed rows. -/
def canonicalLowerCongruenceThresholdBySignedRows (b : Braid) (cutoff : Int) : Option Nat :=
  TwoPowerCongruence.prunedSignedRowThreshold (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

theorem canonicalLowerCongruenceThresholdBySignedRows_eq (b : Braid) (cutoff : Int) :
    canonicalLowerCongruenceThresholdBySignedRows b cutoff = canonicalLowerCongruenceThreshold b cutoff := by
  simp only [canonicalLowerCongruenceThresholdBySignedRows,lowerSaddleMatrix_eq]
  exact TwoPowerCongruence.prunedSignedRowThreshold_eq_threshold
    (lowerMatrix b cutoff) (lowerTarget b cutoff) (lowerMatrix_unit b cutoff)

/-- Compute the threshold by unit-leaf pruning, then signed row and
column reduction. -/
def canonicalLowerCongruenceThresholdBySignedRowsAndColumns (b : Braid) (cutoff : Int) : Option Nat :=
  TwoPowerCongruence.prunedCombinedSignedThreshold (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

theorem canonicalLowerCongruenceThresholdBySignedRowsAndColumns_eq (b : Braid) (cutoff : Int) :
    canonicalLowerCongruenceThresholdBySignedRowsAndColumns b cutoff = canonicalLowerCongruenceThreshold b cutoff := by
  simp only [canonicalLowerCongruenceThresholdBySignedRowsAndColumns,lowerSaddleMatrix_eq]
  exact TwoPowerCongruence.prunedCombinedSignedThreshold_eq_threshold (lowerMatrix b cutoff) (lowerTarget b cutoff)

private def lowerStatesAtHomologicalDegree (b : Braid) (degree cutoff : Int) : List (State b.word) :=
  (ConcreteCube.statesAtHomologicalDegree b.word degree).filter (fun s => decide (s.bidegree.2 < cutoff))

private theorem lowerStatesAtHomologicalDegree_eq (b : Braid) (degree cutoff : Int) :
    lowerStatesAtHomologicalDegree b degree cutoff =
      (states b.word).filter (fun s => decide (s.bidegree.1 = degree ∧ s.bidegree.2 < cutoff)) := by
  rw [lowerStatesAtHomologicalDegree,ConcreteCube.statesAtHomologicalDegree_eq,List.filter_filter]
  congr 1
  funext s
  simp [Bool.and_comm]

private def lowerSystemFromStates (b : Braid) (sources targets : List (State b.word)) :
    TwoPowerCongruence.CongruenceSystem :=
  let source := coordinates sources
  let target := coordinates targets
  ⟨targets.length,sources.length,
    fun i s => IntegralIdempotents.integralSpecializationBasisEntry (source s) (target i),
    fun i => canonicalVectorValue b.word (target i)⟩

/-- The lower system ordered by basis state, before sparse reductions.
Select the two relevant homological degrees before enumerating labels. -/
def canonicalLowerSystem (b : Braid) (cutoff : Int) : TwoPowerCongruence.CongruenceSystem :=
  lowerSystemFromStates b (lowerStatesAtHomologicalDegree b (-1) cutoff) (lowerStatesAtHomologicalDegree b 0 cutoff)

private theorem canonicalLowerSystem_eq (b : Braid) (cutoff : Int) :
    canonicalLowerSystem b cutoff =
      TwoPowerCongruence.CongruenceSystem.ofMatrix (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff) := by
  rw [canonicalLowerSystem,lowerStatesAtHomologicalDegree_eq,lowerStatesAtHomologicalDegree_eq,
    TwoPowerCongruence.CongruenceSystem.ofMatrix,TwoPowerCongruence.packSystem_eq]
  rfl

theorem canonicalLowerSystem_threshold (b : Braid) (cutoff : Int) :
    (canonicalLowerSystem b cutoff).threshold = canonicalLowerCongruenceThreshold b cutoff := by
  rw [canonicalLowerSystem_eq,TwoPowerCongruence.CongruenceSystem.threshold_ofMatrix,lowerSaddleMatrix_eq]
  rfl

/-- Compute the exact lower threshold after duplicate-column saturation
and odd pair contractions in each active component. -/
def canonicalLowerCongruenceThresholdByOddPairContractions (b : Braid) (cutoff : Int) : Option Nat :=
  let system := (canonicalLowerSystem b cutoff).saturateDuplicateColumns
  TwoPowerCongruence.componentOddPairThreshold system.matrix system.target

theorem canonicalLowerCongruenceThresholdByOddPairContractions_eq (b : Braid) (cutoff : Int) :
    canonicalLowerCongruenceThresholdByOddPairContractions b cutoff = canonicalLowerCongruenceThreshold b cutoff := by
  rw [canonicalLowerCongruenceThresholdByOddPairContractions,TwoPowerCongruence.componentOddPairThreshold_eq_threshold]
  exact (canonicalLowerSystem b cutoff).saturateDuplicateColumns_threshold.trans
    (canonicalLowerSystem_threshold b cutoff)

/-- The saturated lower matrix and target, with their reduced dimensions. -/
def canonicalLowerSaturatedSystem (b : Braid) (cutoff : Int) : TwoPowerCongruence.CongruenceSystem :=
  let input := canonicalLowerSystem b cutoff
  (TwoPowerCongruence.CongruenceSystem.ofMatrix input.matrix input.target).saturate

private theorem canonicalLowerSaturatedSystem_eq (b : Braid) (cutoff : Int) :
    canonicalLowerSaturatedSystem b cutoff = (canonicalLowerSystem b cutoff).saturate := by
  unfold canonicalLowerSaturatedSystem
  generalize canonicalLowerSystem b cutoff = input
  cases input
  simp only [TwoPowerCongruence.CongruenceSystem.ofMatrix,TwoPowerCongruence.packSystem_eq]

/-- Compute the threshold after exhausting unit leaves and odd signed pairs. -/
def canonicalLowerSaturatedThreshold (b : Braid) (cutoff : Int) : Option Nat :=
  TwoPowerCongruence.saturatedThreshold (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

theorem canonicalLowerSaturatedThreshold_eq (b : Braid) (cutoff : Int) :
    canonicalLowerSaturatedThreshold b cutoff = canonicalLowerCongruenceThreshold b cutoff := by
  simp only [canonicalLowerSaturatedThreshold,lowerSaddleMatrix_eq]
  exact TwoPowerCongruence.saturatedThreshold_eq_threshold (lowerMatrix b cutoff) (lowerTarget b cutoff)

/-- Incidence profile after substituting the unit leaves of the saturated lower system. -/
def canonicalLowerAffineIncidenceProfile (b : Braid) (cutoff : Int)
    (baseExponent : Nat) : TwoPowerCongruence.IncidenceProfile :=
  (canonicalLowerSystem b cutoff).affineIncidenceProfile baseExponent

/-- Incidence profile after removing common column factors from the reduced lower system. -/
def canonicalLowerNormalizedIncidenceProfile (b : Braid) (cutoff : Int)
    (baseExponent : Nat) : TwoPowerCongruence.IncidenceProfile :=
  (canonicalLowerSystem b cutoff).normalizedIncidenceProfile baseExponent

/-- Compare the modulus with the targets left by contracting sparse columns,
checking active components separately if the full system fails the test. -/
def checkCanonicalLowerPairContraction (b : Braid) (cutoff : Int) (exponent : Nat) : Bool :=
  let system := (canonicalLowerSystem b cutoff).saturateNormalizedColumns
  let final := TwoPowerCongruence.contractPairColumns system.matrix system.target
  (final.hasZeroMatrix && decide (final.maxTargetWeight < 2^exponent)) ||
    system.checkActivePairContractions exponent

/-- Incidence check on the saturated lower congruence system. -/
def canonicalLowerSaturatedIncidenceProfile (b : Braid) (cutoff : Int)
    (baseExponent : Nat) : TwoPowerCongruence.IncidenceProfile :=
  TwoPowerCongruence.saturatedIncidenceProfile (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff) baseExponent

/-- Incidence check and absolute target weight after both signed reductions. -/
def canonicalLowerCombinedSignedIncidenceProfile (b : Braid) (cutoff : Int)
    (baseExponent : Nat) : TwoPowerCongruence.IncidenceProfile :=
  TwoPowerCongruence.prunedCombinedSignedIncidenceProfile
    (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff) baseExponent

/-- Incidence check and absolute target weight after combining signed rows. -/
def canonicalLowerSignedRowIncidenceProfile (b : Braid) (cutoff : Int)
    (baseExponent : Nat) : TwoPowerCongruence.IncidenceProfile :=
  TwoPowerCongruence.prunedSignedRowIncidenceProfile
    (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff) baseExponent

/-- Number of source variables after pruning and identifying the
surviving signed pair relations. -/
def canonicalLowerSignedPairSourceCount (b : Braid) (cutoff : Int) : Nat :=
  TwoPowerCongruence.prunedSignedPairColumnCount (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

/-- Largest number of reduced variables in a block meeting the canonical
target after unit-leaf pruning and signed pair collapse. -/
def canonicalLowerSignedPairActiveSourceCount (b : Braid) (cutoff : Int) : Nat :=
  TwoPowerCongruence.prunedSignedPairActiveColumnCount (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

/-- Largest number of surviving source states represented by one reduced variable. -/
def canonicalLowerSignedPairMaxClassSize (b : Braid) (cutoff : Int) : Nat :=
  TwoPowerCongruence.prunedSignedPairMaxClassSize (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

/-- Order bound from the signed pair class sizes for at most two
variables per active reduced component. -/
def canonicalLowerSignedPairTwoColumnOrderBound (b : Braid) (cutoff : Int) : Nat :=
  TwoPowerCongruence.prunedSignedPairTwoColumnOrderBound (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

/-- Incidence check and nonzero target count after pruning and signed pair collapse. -/
def canonicalLowerSignedPairIncidenceProfile (b : Braid) (cutoff : Int)
    (baseExponent : Nat) : TwoPowerCongruence.IncidenceProfile :=
  TwoPowerCongruence.prunedSignedPairIncidenceProfile
    (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff) baseExponent

/-- States in the surviving lower rows, in the original order. -/
def canonicalLowerPrunedTargets (b : Braid) (cutoff : Int) : List (State b.word) :=
  (TwoPowerCongruence.prunedIndices (lowerMatrix b cutoff) (lowerTarget b cutoff)).1.map
    (coordinates (canonicalLowerTargets b cutoff))

/-- States in the surviving lower columns, in the original order. -/
def canonicalLowerPrunedSources (b : Braid) (cutoff : Int) : List (State b.word) :=
  (TwoPowerCongruence.prunedIndices (lowerMatrix b cutoff) (lowerTarget b cutoff)).2.map
    (coordinates (canonicalLowerSources b cutoff))

/-- Check that each surviving row with zero canonical target has at
most one surviving source. -/
def checkCanonicalLowerPrunedZeroTargetSingleSourceRows (b : Braid) (cutoff : Int) : Bool :=
  let sources := canonicalLowerPrunedSources b cutoff
  (canonicalLowerPrunedTargets b cutoff).all fun t =>
    canonicalVectorValue b.word t != 0 ||
      decide ((sources.filter fun s => integralSpecialization (integralBasis s) t != 0).length ≤ 1)

/-- Check that the surviving zero-target rows have at most two
sources and their components separate the nonzero canonical rows. -/
def checkCanonicalLowerPrunedSeparatedZeroTargetPairs (b : Braid) (cutoff : Int) : Bool :=
  TwoPowerCongruence.checkPrunedSeparatedZeroTargetPairs (lowerMatrix b cutoff) (lowerTarget b cutoff)

/-- Check separation and sign balance of the surviving zero-target
pair relations. -/
def checkCanonicalLowerPrunedBalancedSeparatedZeroTargetPairs (b : Braid) (cutoff : Int) : Bool :=
  TwoPowerCongruence.checkPrunedBalancedSeparatedZeroTargetPairs (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

theorem canonicalLowerCongruenceThreshold_none_of_pruned_separated_zero_target_pairs (b : Braid) (cutoff : Int)
    (checked : checkCanonicalLowerPrunedSeparatedZeroTargetPairs b cutoff = true)
    (four : TwoPowerCongruence.Allows (canonicalLowerCongruenceThreshold b cutoff) 2) :
    canonicalLowerCongruenceThreshold b cutoff = none :=
  TwoPowerCongruence.threshold_none_of_checkPrunedSeparatedZeroTargetPairs
    (lowerMatrix b cutoff) (lowerTarget b cutoff) checked (lowerMatrix_unit b cutoff)
    (fun i nonzero => by have bound := lowerTarget_unit b cutoff i; omega)
    ((TwoPowerCongruence.threshold_valid 2 ..).mpr four)

private theorem canonicalLowerPruned_no_zero_target_overlap (b : Braid) (cutoff : Int)
    (checked : checkCanonicalLowerPrunedZeroTargetSingleSourceRows b cutoff = true) :
    ∀ t ∈ canonicalLowerPrunedTargets b cutoff, canonicalVector b.word t = 0 →
      ∀ s ∈ canonicalLowerPrunedSources b cutoff, ∀ u ∈ canonicalLowerPrunedSources b cutoff,
        integralSpecialization (integralBasis s) t ≠ 0 → integralSpecialization (integralBasis u) t ≠ 0 →
          s = u := by
  intro t ht targetZero s hs u hu first second
  let row := (canonicalLowerPrunedSources b cutoff).filter fun s => integralSpecialization (integralBasis s) t != 0
  have zero : canonicalVectorValue b.word t = 0 := (canonicalVectorValue_eq ..).trans targetZero
  have small : row.length ≤ 1 := by
    have yes := List.all_eq_true.mp checked t ht
    simpa [row,zero] using yes
  exact eq_of_mem_of_length_le_one small (List.mem_filter.mpr ⟨hs,by simpa using first⟩)
    (List.mem_filter.mpr ⟨hu,by simpa using second⟩)

/-- Largest number of surviving sources in a component with nonzero
canonical target after removing unit leaf pivots. -/
def canonicalLowerPrunedActiveSourceCount (b : Braid) (cutoff : Int) : Nat :=
  TwoPowerCongruence.prunedActiveSupportColumnCount (lowerMatrix b cutoff) (lowerTarget b cutoff)

/-- Maximum number of surviving targets reached by a source in an active block. -/
def canonicalLowerPrunedActiveMaxColumnSupport (b : Braid) (cutoff : Int) : Nat :=
  TwoPowerCongruence.prunedActiveMaxColumnSupport (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

/-- Maximum number of surviving nonzero canonical coordinates in one
support component. -/
def canonicalLowerPrunedActiveTargetCount (b : Braid) (cutoff : Int) : Nat :=
  TwoPowerCongruence.prunedActiveSupportTargetCount (lowerSaddleMatrix b cutoff) (lowerTarget b cutoff)

theorem canonicalLowerCongruenceThreshold_pruned_incidence_order_bound (b : Braid) (cutoff : Int)
    (incidence : canonicalLowerPrunedActiveMaxColumnSupport b cutoff ≤ 2)
    (e : Nat) (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (positive : 0 < e) :
    2^e ≤ canonicalLowerPrunedActiveTargetCount b cutoff := by
  simp only [canonicalLowerPrunedActiveMaxColumnSupport,lowerSaddleMatrix_eq] at incidence
  simp only [canonicalLowerPrunedActiveTargetCount,lowerSaddleMatrix_eq]
  exact TwoPowerCongruence.threshold_incidence_order_bound_after_pruning
    (lowerMatrix b cutoff) (lowerTarget b cutoff) (lowerMatrix_unit b cutoff) (lowerTarget_unit b cutoff)
    incidence e finite positive

theorem canonicalLowerCongruenceThreshold_pruned_exponent_bound (b : Braid) (cutoff : Int) (e : Nat)
    (finite : canonicalLowerCongruenceThreshold b cutoff = some e) :
    e+1 ≤ 2^(canonicalLowerPrunedActiveSourceCount b cutoff) := by
  have bound := TwoPowerCongruence.threshold_exponent_bound_after_pruning
    (lowerMatrix b cutoff) (lowerTarget b cutoff) 0 e
    (fun i => ⟨lowerTarget_unit b cutoff i,lowerMatrix_unit b cutoff i⟩) finite
  simpa only [canonicalLowerPrunedActiveSourceCount,Nat.zero_add,Nat.mul_one] using bound

private theorem lowerMatrix_canonical_target_unique (b : Braid) (cutoff : Int)
    (j k : Fin (canonicalLowerTargets b cutoff).length) (s : Fin (canonicalLowerSources b cutoff).length)
    (bj : lowerTarget b cutoff j ≠ 0) (bk : lowerTarget b cutoff k ≠ 0)
    (pj : lowerMatrix b cutoff j s ≠ 0) (pk : lowerMatrix b cutoff k s ≠ 0) : j = k := by
  let t := coordinates (canonicalLowerTargets b cutoff)
  let source := coordinates (canonicalLowerSources b cutoff)
  have jt : canonicalVector b.word (t j) ≠ 0 := by
    rw [← canonicalVectorValue_eq]
    exact bj
  have kt : canonicalVector b.word (t k) ≠ 0 := by
    rw [← canonicalVectorValue_eq]
    exact bk
  exact coordinates_injective ((ConcreteCube.states_nodup b.word).filter _)
    (IntegralIdempotents.integralSpecialization_canonical_target_unique (source s) (t j) (t k) jt kt pj pk)

/-- With one reduced variable per active block, the largest surviving
signed pair class bounds the full order of a finite positive obstruction. -/
theorem canonicalLowerCongruenceThreshold_signedPair_order_bound (b : Braid) (cutoff : Int)
    (width : canonicalLowerSignedPairActiveSourceCount b cutoff ≤ 1)
    (e : Nat) (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (positive : 0 < e) :
    2^e ≤ canonicalLowerSignedPairMaxClassSize b cutoff := by
  simp only [canonicalLowerSignedPairActiveSourceCount,lowerSaddleMatrix_eq] at width
  simp only [canonicalLowerSignedPairMaxClassSize,lowerSaddleMatrix_eq]
  exact TwoPowerCongruence.threshold_order_bound_after_signedPair_collapse
    (lowerMatrix b cutoff) (lowerTarget b cutoff) width (lowerMatrix_unit b cutoff)
    (lowerTarget_unit b cutoff) (lowerMatrix_canonical_target_unique b cutoff) e finite positive

theorem canonicalLowerCongruenceThreshold_signedPair_two_column_order_bound (b : Braid) (cutoff : Int)
    (width : canonicalLowerSignedPairActiveSourceCount b cutoff ≤ 2)
    (e : Nat) (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (positive : 0 < e) :
    2^e ≤ canonicalLowerSignedPairTwoColumnOrderBound b cutoff := by
  simp only [canonicalLowerSignedPairActiveSourceCount,lowerSaddleMatrix_eq] at width
  simp only [canonicalLowerSignedPairTwoColumnOrderBound,lowerSaddleMatrix_eq]
  exact TwoPowerCongruence.threshold_order_bound_for_two_columns_after_signedPair_collapse
    (lowerMatrix b cutoff) (lowerTarget b cutoff) width (lowerMatrix_unit b cutoff)
    (lowerTarget_unit b cutoff) (lowerMatrix_canonical_target_unique b cutoff) e finite positive

theorem canonicalLowerCongruenceThreshold_signedPair_incidence_order_bound (b : Braid) (cutoff : Int)
    (base : Nat) (checked : (canonicalLowerSignedPairIncidenceProfile b cutoff (base+1)).checked = true)
    (e : Nat) (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (started : base+1 ≤ e) :
    2^e ≤ (canonicalLowerSignedPairIncidenceProfile b cutoff (base+1)).maxTargets := by
  simp only [canonicalLowerSignedPairIncidenceProfile,lowerSaddleMatrix_eq] at checked ⊢
  exact TwoPowerCongruence.threshold_signedPair_incidence_order_bound_after_pruning
    (lowerMatrix b cutoff) (lowerTarget b cutoff) (lowerMatrix_unit b cutoff)
    (lowerTarget_unit b cutoff) base checked e finite started

theorem canonicalLowerCongruenceThreshold_signedRow_incidence_weight_bound (b : Braid) (cutoff : Int)
    (base : Nat) (checked : (canonicalLowerSignedRowIncidenceProfile b cutoff (base+1)).checked = true)
    (e : Nat) (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (started : base+1 ≤ e) :
    2^e ≤ (canonicalLowerSignedRowIncidenceProfile b cutoff (base+1)).maxTargetWeight := by
  simp only [canonicalLowerSignedRowIncidenceProfile,lowerSaddleMatrix_eq] at checked ⊢
  exact TwoPowerCongruence.threshold_signedRow_incidence_weight_bound_after_pruning
    (lowerMatrix b cutoff) (lowerTarget b cutoff) (lowerMatrix_unit b cutoff) base checked e finite started

theorem canonicalLowerCongruenceThreshold_combinedSigned_incidence_weight_bound (b : Braid) (cutoff : Int)
    (base : Nat) (checked : (canonicalLowerCombinedSignedIncidenceProfile b cutoff (base+1)).checked = true)
    (e : Nat) (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (started : base+1 ≤ e) :
    2^e ≤ (canonicalLowerCombinedSignedIncidenceProfile b cutoff (base+1)).maxTargetWeight := by
  simp only [canonicalLowerCombinedSignedIncidenceProfile,lowerSaddleMatrix_eq] at checked ⊢
  exact TwoPowerCongruence.threshold_combinedSigned_incidence_weight_bound_after_pruning
    (lowerMatrix b cutoff) (lowerTarget b cutoff) base checked e finite started

theorem canonicalLowerCongruenceThreshold_saturated_incidence_weight_bound (b : Braid) (cutoff : Int)
    (base : Nat) (checked : (canonicalLowerSaturatedIncidenceProfile b cutoff (base+1)).checked = true)
    (e : Nat) (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (started : base+1 ≤ e) :
    2^e ≤ (canonicalLowerSaturatedIncidenceProfile b cutoff (base+1)).maxTargetWeight := by
  simp only [canonicalLowerSaturatedIncidenceProfile,lowerSaddleMatrix_eq] at checked ⊢
  exact TwoPowerCongruence.threshold_saturated_incidence_weight_bound
    (lowerMatrix b cutoff) (lowerTarget b cutoff) base checked e finite started

private theorem lowerMatrix_no_two_source_pattern (b : Braid) (cutoff : Int) :
    ¬ TwoPowerCongruence.MatrixTwoSourcePattern (lowerMatrix b cutoff) (lowerTarget b cutoff) := by
  rintro ⟨s,u,_,_,j,k,_,_,pj,qj,pk,_,opposite,_,bj,bk⟩
  have same := lowerMatrix_canonical_target_unique b cutoff j k s bj bk pj pk
  subst k
  change lowerMatrix b cutoff j s * lowerMatrix b cutoff j u =
    -(lowerMatrix b cutoff j s * lowerMatrix b cutoff j u) at opposite
  have nonzero : lowerMatrix b cutoff j s * lowerMatrix b cutoff j u ≠ 0 := Int.mul_ne_zero pj qj
  exact nonzero (by omega)

/-- A positive finite threshold forces a surviving zero-target row
with two sources. One of those sources also meets a surviving
nonzero canonical coordinate. -/
theorem canonicalLowerCongruenceThreshold_pruned_zero_target_overlap (b : Braid) (cutoff : Int)
    (e : Nat) (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (positive : 1 ≤ e) :
    let entry (s t : State b.word) := integralSpecialization (fun w => if s == w then 1 else 0) t
    ∃ v ∈ canonicalLowerPrunedTargets b cutoff, ∃ t ∈ canonicalLowerPrunedTargets b cutoff,
      canonicalVector b.word v ≠ 0 ∧ canonicalVector b.word t = 0 ∧
      ∃ s ∈ canonicalLowerPrunedSources b cutoff, ∃ u ∈ canonicalLowerPrunedSources b cutoff,
        s ≠ u ∧ entry s v ≠ 0 ∧ entry s t ≠ 0 ∧ entry u t ≠ 0 := by
  let a := lowerMatrix b cutoff
  let b₀ := lowerTarget b cutoff
  obtain ⟨i,hi,bi⟩ := TwoPowerCongruence.exists_pruned_nonzero_target a b₀ e finite
  have soluble := (TwoPowerCongruence.threshold_valid 1 _ _ a b₀).mpr (by
    change TwoPowerCongruence.Allows (canonicalLowerCongruenceThreshold b cutoff) 1
    simpa only [finite,TwoPowerCongruence.Allows] using positive)
  obtain ⟨s,hs,k,hk,u,hu,bk,distinct,first,second,third⟩ :=
    TwoPowerCongruence.prunedIndices_zero_target_overlap a b₀
      (lowerMatrix_unit b cutoff) (lowerTarget_unit b cutoff)
      (lowerMatrix_canonical_target_unique b cutoff) soluble i hi bi
  let tgt := coordinates (canonicalLowerTargets b cutoff)
  let src := coordinates (canonicalLowerSources b cutoff)
  dsimp only
  refine ⟨tgt i,List.mem_map_of_mem hi,tgt k,List.mem_map_of_mem hk,?_,?_,
    src s,List.mem_map_of_mem hs,src u,List.mem_map_of_mem hu,?_,first,second,third⟩
  · rw [← canonicalVectorValue_eq]
    exact bi
  · rw [← canonicalVectorValue_eq]
    exact bk
  · exact fun same => distinct (coordinates_injective ((ConcreteCube.states_nodup b.word).filter _) same)

/-- Two sources per surviving active block suffice to bound the braid
exponent by one. The sign obstruction in a general unit matrix cannot
occur among canonical-supported rows. -/
theorem canonicalLowerCongruenceThreshold_pruned_le_one (b : Braid) (cutoff : Int) (e : Nat)
    (width : canonicalLowerPrunedActiveSourceCount b cutoff ≤ 2)
    (finite : canonicalLowerCongruenceThreshold b cutoff = some e) : e ≤ 1 := by
  apply Classical.byContradiction
  intro notSmall
  have pattern := TwoPowerCongruence.threshold_two_source_pattern_after_pruning
    (lowerMatrix b cutoff) (lowerTarget b cutoff) width
    (lowerMatrix_unit b cutoff) (lowerTarget_unit b cutoff) e finite (by omega)
  exact lowerMatrix_no_two_source_pattern b cutoff pattern.2

/-- Largest number of source states in a lower support component
meeting a nonzero canonical coordinate. -/
def canonicalLowerActiveSourceCount (b : Braid) (cutoff : Int) : Nat :=
  TwoPowerCongruence.activeSupportColumnCount (lowerMatrix b cutoff) (lowerTarget b cutoff)

/-- In the presence of disconnected support the exponent bound uses
the largest component meeting the canonical vector. -/
theorem canonicalLowerCongruenceThreshold_active_exponent_bound (b : Braid) (cutoff : Int) (e : Nat)
    (finite : canonicalLowerCongruenceThreshold b cutoff = some e) :
    e+1 ≤ 2^(canonicalLowerActiveSourceCount b cutoff) := by
  have bound := TwoPowerCongruence.threshold_exponent_bound_of_active_blocks
    (lowerMatrix b cutoff) (lowerTarget b cutoff) 0 e
      (fun i => ⟨lowerTarget_unit b cutoff i,lowerMatrix_unit b cutoff i⟩) finite
  simpa only [canonicalLowerActiveSourceCount,Nat.zero_add,Nat.mul_one] using bound

/-- Edges of the lower boundary support graph. Vertices tagged zero
are targets and vertices tagged one are sources, each in its
certificate order. -/
def canonicalLowerSupportEdges (b : Braid) (cutoff : Int) : List Edge :=
  TwoPowerCongruence.supportEdges (lowerMatrix b cutoff)

/-- At exponent at least two, some overlapping lower target belongs
to a component meeting a nonzero canonical coordinate. -/
theorem canonicalLowerCongruenceThreshold_has_connected_overlap (b : Braid) (cutoff : Int) (e : Nat)
    (finite : canonicalLowerCongruenceThreshold b cutoff = some e) (atLeast : 2 ≤ e) :
    ∃ t ∈ canonicalLowerTargets b cutoff, ∃ v ∈ canonicalLowerTargets b cutoff,
      canonicalVector b.word v ≠ 0 ∧
      ComponentGraph.Connected (canonicalLowerSupportEdges b cutoff)
        (0,(canonicalLowerTargets b cutoff).idxOf t) (0,(canonicalLowerTargets b cutoff).idxOf v) ∧
      ∃ s ∈ canonicalLowerSources b cutoff, ∃ u ∈ canonicalLowerSources b cutoff,
        s ≠ u ∧ integralSpecialization (fun w => if s == w then 1 else 0) t ≠ 0 ∧
          integralSpecialization (fun w => if u == w then 1 else 0) t ≠ 0 := by
  obtain ⟨i,j,s,u,distinct,first,second,detects,connected⟩ :=
    TwoPowerCongruence.exists_connected_overlap_of_threshold_at_least_two
      (lowerMatrix b cutoff) (lowerTarget b cutoff) e finite atLeast
      (fun i s => by have h := lowerMatrix_unit b cutoff i s; omega)
      (fun i => by have h := lowerTarget_unit b cutoff i; omega)
  let src := canonicalLowerSources b cutoff
  let tgt := canonicalLowerTargets b cutoff
  have srcNd : src.Nodup := (ConcreteCube.states_nodup b.word).filter _
  have tgtNd : tgt.Nodup := (ConcreteCube.states_nodup b.word).filter _
  refine ⟨coordinates tgt i, coordinate_present tgt i, coordinates tgt j, coordinate_present tgt j, ?_, ?_,
    coordinates src s,coordinate_present src s,coordinates src u,coordinate_present src u,?_,first,second⟩
  · rw [← canonicalVectorValue_eq]
    exact detects
  · change ComponentGraph.Connected (canonicalLowerSupportEdges b cutoff)
      (0,tgt.idxOf (coordinates tgt i)) (0,tgt.idxOf (coordinates tgt j))
    simp only [coordinates_eq,tgtNd.idxOf_getElem]
    exact connected
  · intro eq
    have same := congrArg src.idxOf eq
    simp only [coordinates_eq,srcNd.idxOf_getElem] at same
    exact distinct (Fin.ext same)

private theorem canonicalLowerBoundaryModTwoPower_iff_soluble (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) :
    canonicalLowerBoundaryModTwoPower b cutoff j ↔
      TwoPowerCongruence.Soluble j (List.finRange _) (lowerMatrix b cutoff) (lowerTarget b cutoff) := by
  constructor
  · intro boundary
    have left := (canonicalLowerBoundaryModTwoPower_iff_solver b knot cutoff j).mp boundary
    have valid := TwoPowerCongruence.solve_valid j _ _ (lowerMatrix b cutoff) (lowerTarget b cutoff)
    cases result : TwoPowerCongruence.solve j _ _ (lowerMatrix b cutoff) (lowerTarget b cutoff) with
    | inl x =>
      rw [result] at valid
      exact ⟨x,valid⟩
    | inr w => simp [solveCanonicalLowerCongruence,result] at left
  · rintro ⟨x,h⟩
    apply canonicalLowerBoundaryModTwoPower_of_check b cutoff j (List.ofFn x)
    unfold checkCanonicalLowerCongruence
    rw [Bool.and_eq_true, beq_iff_eq, List.length_ofFn, List.all_eq_true]
    refine ⟨rfl, fun t ht => ?_⟩
    obtain ⟨i,rfl⟩ := coordinate_exists _ ht
    rw [lowerMatrix_apply,beq_iff_eq]
    exact Int.dvd_iff_emod_eq_zero.mp (h i (List.mem_finRange i))

/-- The state-ordered lower system computes the lower boundary congruence. -/
theorem canonicalLowerBoundaryModTwoPower_iff_lower_system (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) :
    let system := canonicalLowerSystem b cutoff
    canonicalLowerBoundaryModTwoPower b cutoff j ↔
      TwoPowerCongruence.Soluble j (List.finRange system.rowCount) system.matrix system.target := by
  let soluble (system : TwoPowerCongruence.CongruenceSystem) :=
    TwoPowerCongruence.Soluble j (List.finRange system.rowCount) system.matrix system.target
  change canonicalLowerBoundaryModTwoPower b cutoff j ↔ soluble (canonicalLowerSystem b cutoff)
  rw [canonicalLowerSystem_eq,lowerSaddleMatrix_eq,TwoPowerCongruence.CongruenceSystem.ofMatrix,
    TwoPowerCongruence.packSystem_eq]
  exact canonicalLowerBoundaryModTwoPower_iff_soluble b knot cutoff j

theorem canonicalLowerCongruenceThreshold_spec (b : Braid) (knot : IsKnot b) (cutoff : Int) (j : Nat) :
    canonicalLowerBoundaryModTwoPower b cutoff j ↔
      TwoPowerCongruence.Allows (canonicalLowerCongruenceThreshold b cutoff) j :=
  (canonicalLowerBoundaryModTwoPower_iff_soluble b knot cutoff j).trans
    (TwoPowerCongruence.threshold_valid j ..)

theorem canonicalLowerCongruenceThreshold_eq_some_iff (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (k : Nat) :
    canonicalLowerCongruenceThreshold b cutoff = some k ↔
      canonicalLowerBoundaryModTwoPower b cutoff k ∧ ¬ canonicalLowerBoundaryModTwoPower b cutoff (k+1) :=
  (TwoPowerCongruence.threshold_eq_some_iff k ..).trans
    (and_congr (canonicalLowerBoundaryModTwoPower_iff_soluble b knot cutoff k).symm
      (not_congr (canonicalLowerBoundaryModTwoPower_iff_soluble b knot cutoff (k+1))).symm)

/-- The boundary and obstruction checkers independently certify a finite
threshold using the two adjacent exponents. -/
theorem canonicalLowerCongruenceThreshold_of_checks (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (k : Nat) (coeffs weights : List Int)
    (boundary : checkCanonicalLowerCongruence b cutoff k coeffs = true)
    (obstruction : checkCanonicalLowerCongruenceObstruction b cutoff (k+1) weights = true) :
    canonicalLowerCongruenceThreshold b cutoff = some k :=
  (canonicalLowerCongruenceThreshold_eq_some_iff b knot cutoff k).mpr
    ⟨canonicalLowerBoundaryModTwoPower_of_check b cutoff k coeffs boundary,
      not_canonicalLowerBoundaryModTwoPower_of_check b knot cutoff (k+1) weights obstruction⟩

open IntegralIdempotents (canonicalCoordinate canonicalCoordinate_canonicalVector
  canonicalCoordinate_integralSpecialization integralSpecialization_canonicalVector)
open UnreducedCube (parity)

private theorem integral_cycle_of_scaled_lower_solution (b : Braid) (cutoff : Int) (m : Int)
    (x : Fin (canonicalLowerSources b cutoff).length → Int)
    (exactEq : ∀ i, TwoPowerCongruence.dot (List.finRange _) (lowerMatrix b cutoff i) x = m * lowerTarget b cutoff i) :
    ∃ z : State b.word → Int, integralSupportedAbove cutoff z ∧
      integralSpecialization z = (fun _ => 0) ∧ canonicalCoordinate b.word z = m := by
  let w := readLowerCoefficients b cutoff (List.ofFn x)
  let z (t : State b.word) := m * canonicalVector b.word t - integralSpecialization w t
  have degree : projectHomological (-1) w = w := by
    funext t
    by_cases source : t ∈ canonicalLowerSources b cutoff
    · have d := ((canonicalLowerSources_mem b cutoff t).mp source).1
      exact ite_eq_left d
    · have zero : w t = 0 := by simp [w,readLowerCoefficients,source]
      simp [projectHomological,zero]
  have zHigh : integralSupportedAbove cutoff z := by
    intro t ht
    by_cases tDegree : t.bidegree.1 = 0
    · have mem := (canonicalLowerTargets_mem b cutoff t).mpr ⟨tDegree,ht⟩
      obtain ⟨i,rfl⟩ := coordinate_exists _ mem
      change m * canonicalVector b.word _ - integralSpecialization w _ = 0
      rw [show w = readLowerCoefficients b cutoff (List.ofFn x) from rfl, lowerMatrix_apply]
      rw [exactEq i]
      change m * canonicalVector b.word _ - m * canonicalVectorValue b.word _ = 0
      rw [canonicalVectorValue_eq,Int.sub_self]
    · have zero : integralSpecialization w t = 0 := by
        conv => lhs; rw [← degree,integralSpecialization_projectHomological]
        exact ite_eq_right (fun h => tDegree (by simpa using h))
      simp [z,zero,canonicalVector_eq_zero_off_degree_zero tDegree]
  refine ⟨z,zHigh,?_,?_⟩
  · change integralSpecialization (fun t => m * canonicalVector b.word t - integralSpecialization w t) = _
    rw [integralSpecialization_difference,integralSpecialization_scale,
      integralSpecialization_canonicalVector,integralSpecialization_square]
    funext t
    simp
  · have calcValue : canonicalCoordinate b.word z =
          m * canonicalCoordinate b.word (canonicalVector b.word) - canonicalCoordinate b.word (integralSpecialization w) := by
        simp only [z,canonicalCoordinate,Int.sub_mul,sum_sub_map,Int.mul_assoc,mul_sum_map]
    rw [calcValue,canonicalCoordinate_canonicalVector,canonicalCoordinate_integralSpecialization,
      Int.mul_one,Int.sub_zero]

/-- A rational canonical lift is equivalent to rational solvability of the lower system. -/
theorem rationalCanonicalClassAbove_iff_lower_solution (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    rationalCanonicalClassAbove b cutoff ↔ (canonicalLowerSystem b cutoff).RationallySoluble := by
  rw [canonicalLowerSystem_eq,lowerSaddleMatrix_eq,TwoPowerCongruence.CongruenceSystem.RationallySoluble,
    TwoPowerCongruence.CongruenceSystem.ofMatrix,TwoPowerCongruence.packSystem_eq]
  constructor
  · intro high
    obtain ⟨m,nonzero,w,agreesBelow⟩ := projectedCanonical_boundary_multiple b knot cutoff high
    let src := canonicalLowerSources b cutoff
    let x := w ∘ coordinates src
    have entries : List.ofFn x = src.map w := by
      apply List.ext_getElem (by simp)
      intro s hs ht
      simp only [List.getElem_ofFn,List.getElem_map,x,Function.comp_apply,coordinates_eq]
    let homogeneous := projectHomological (-1) w
    let low := projectBelow cutoff homogeneous
    refine ⟨m,x,nonzero,fun i => ?_⟩
    let t := coordinates (canonicalLowerTargets b cutoff) i
    obtain ⟨degree,below⟩ := (canonicalLowerTargets_mem b cutoff t).mp (coordinate_present _ i)
    have agrees : ∀ t, t.bidegree.2 < cutoff → low t = homogeneous t := fun _ h => ite_eq_left h
    have projected : integralSpecialization homogeneous t = integralSpecialization w t := by
      rw [show homogeneous = projectHomological (-1) w from rfl,integralSpecialization_projectHomological]
      exact ite_eq_left (by simpa using degree)
    rw [← lowerMatrix_apply,entries,readLowerCoefficients_map,
      integralSpecialization_agrees_below b knot cutoff low homogeneous agrees t below,projected]
    change integralSpecialization w t = m * canonicalVectorValue b.word t
    simpa only [projectBelow,below,ite_true,canonicalVectorValue_eq] using congrFun agreesBelow t
  · rintro ⟨m,x,nonzero,exactEq⟩
    obtain ⟨z,high,closed,coordinate⟩ := integral_cycle_of_scaled_lower_solution b cutoff m x exactEq
    exact rationalClassAbove_of_nonzero_integral_cycle b cutoff z closed high (coordinate ▸ nonzero)

/-- At every cutoff, a knot has a rational canonical lift exactly when
its saturated lower system has a solution with a nonzero denominator. -/
theorem rationalCanonicalClassAbove_iff_saturated_lower_solution (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    rationalCanonicalClassAbove b cutoff ↔ (canonicalLowerSaturatedSystem b cutoff).RationallySoluble := by
  rw [canonicalLowerSaturatedSystem_eq,TwoPowerCongruence.CongruenceSystem.saturate_rationallySoluble_iff]
  exact rationalCanonicalClassAbove_iff_lower_solution b knot cutoff

/-- An unbounded congruence threshold is equivalent to an integral cycle
above the cutoff with odd canonical coordinate. -/
theorem canonicalLowerCongruenceThreshold_none_iff (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    canonicalLowerCongruenceThreshold b cutoff = none ↔
      ∃ z : State b.word → Int, integralSupportedAbove cutoff z ∧
        integralSpecialization z = (fun _ => 0) ∧ parity (canonicalCoordinate b.word z) = true := by
  constructor
  · intro h
    obtain ⟨m,x,oddM,exactEq⟩ := (TwoPowerCongruence.threshold_none_iff _ _ _ _).mp h
    obtain ⟨z,high,closed,coordinate⟩ := integral_cycle_of_scaled_lower_solution b cutoff m x
      (fun i => exactEq i (List.mem_finRange i))
    exact ⟨z,high,closed,by simp [coordinate,parity,oddM]⟩
  · rintro ⟨z,high,closed,odd⟩
    cases t : canonicalLowerCongruenceThreshold b cutoff with
    | none => rfl
    | some k =>
      have highMod : canonicalAboveModTwoPower b cutoff (k+1) :=
        ⟨z,high,odd,fun t => by rw [congrFun closed t]; exact Int.dvd_zero _⟩
      have boundary := (canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff k).mp highMod
      have yes := (canonicalLowerCongruenceThreshold_spec b knot cutoff (k+1)).mp boundary
      rw [t] at yes
      exact (Nat.not_succ_le_self k yes).elim

/-- Rational exclusion gives a finite lower congruence threshold in
every quantum cutoff of a knot braid. -/
theorem canonicalLowerCongruenceThreshold_finite_of_rational_exclusion (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (excluded : ¬ rationalCanonicalClassAbove b cutoff) :
    ∃ k, canonicalLowerCongruenceThreshold b cutoff = some k := by
  cases t : canonicalLowerCongruenceThreshold b cutoff with
  | none =>
    obtain ⟨z,high,closed,odd⟩ := (canonicalLowerCongruenceThreshold_none_iff b knot cutoff).mp t
    exact (excluded (rationalClassAbove_of_odd_integral_cycle b cutoff z closed high odd)).elim
  | some k => exact ⟨k,rfl⟩

/-- Sparse surviving zero-target rows let the binary canonical level
lift to the rational filtration at the same cutoff. -/
theorem rationalCanonicalClassAbove_of_pruned_zero_target_single_sources (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (checked : checkCanonicalLowerPrunedZeroTargetSingleSourceRows b cutoff = true)
    (binary : Reduction.canonicalClassAbove b cutoff) : rationalCanonicalClassAbove b cutoff := by
  apply Classical.byContradiction
  intro excluded
  obtain ⟨e,finite⟩ := canonicalLowerCongruenceThreshold_finite_of_rational_exclusion b knot cutoff excluded
  have lower := (canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff 0).mp
    ((canonicalAboveModTwoPower_one_iff b knot cutoff).mpr binary)
  have positive : 1 ≤ e := by
    simpa only [finite,TwoPowerCongruence.Allows] using
      (canonicalLowerCongruenceThreshold_spec b knot cutoff 1).mp lower
  obtain ⟨v,_,t,ht,_,zero,s,hs,u,hu,distinct,_,first,second⟩ :=
    canonicalLowerCongruenceThreshold_pruned_zero_target_overlap b cutoff e finite positive
  exact distinct (canonicalLowerPruned_no_zero_target_overlap b cutoff checked t ht zero s hs u hu first second)

/-- With separated zero-target relations, a mod-four canonical lift
above the cutoff yields a rational lift above the same cutoff. -/
theorem rationalCanonicalClassAbove_of_pruned_separated_zero_target_pairs (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (checked : checkCanonicalLowerPrunedSeparatedZeroTargetPairs b cutoff = true)
    (four : canonicalAboveModTwoPower b cutoff 2) : rationalCanonicalClassAbove b cutoff := by
  have lower := (canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff 1).mp four
  have none := canonicalLowerCongruenceThreshold_none_of_pruned_separated_zero_target_pairs b cutoff checked
    ((canonicalLowerCongruenceThreshold_spec b knot cutoff 2).mp lower)
  obtain ⟨z,high,closed,odd⟩ := (canonicalLowerCongruenceThreshold_none_iff b knot cutoff).mp none
  exact rationalClassAbove_of_odd_integral_cycle b cutoff z closed high odd

/-- Balanced separated zero-target relations lift the binary canonical
class to the rational filtration at the same cutoff. -/
theorem rationalCanonicalClassAbove_of_pruned_balanced_separated_zero_target_pairs
    (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (checked : checkCanonicalLowerPrunedBalancedSeparatedZeroTargetPairs b cutoff = true)
    (binary : Reduction.canonicalClassAbove b cutoff) : rationalCanonicalClassAbove b cutoff := by
  have lower := (canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff 0).mp
    ((canonicalAboveModTwoPower_one_iff b knot cutoff).mpr binary)
  have checkMatrix : TwoPowerCongruence.checkPrunedBalancedSeparatedZeroTargetPairs
      (lowerMatrix b cutoff) (lowerTarget b cutoff) = true := by
    simpa only [checkCanonicalLowerPrunedBalancedSeparatedZeroTargetPairs,lowerSaddleMatrix_eq] using checked
  have none : canonicalLowerCongruenceThreshold b cutoff = none :=
    TwoPowerCongruence.threshold_none_of_checkPrunedBalancedSeparatedZeroTargetPairs
      (lowerMatrix b cutoff) (lowerTarget b cutoff) checkMatrix (lowerMatrix_unit b cutoff)
      (fun i nonzero => by have bound := lowerTarget_unit b cutoff i; omega)
      ((canonicalLowerBoundaryModTwoPower_iff_soluble b knot cutoff 1).mp lower)
  obtain ⟨z,high,closed,odd⟩ := (canonicalLowerCongruenceThreshold_none_iff b knot cutoff).mp none
  exact rationalClassAbove_of_odd_integral_cycle b cutoff z closed high odd

private theorem rationalCanonicalClassAbove_of_lower_order_bound (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (base bound : Nat) (small : bound < 2^(base+1))
    (orderBound : ∀ e, canonicalLowerCongruenceThreshold b cutoff = some e → base+1 ≤ e → 2^e ≤ bound)
    (modular : canonicalAboveModTwoPower b cutoff (base+1)) : rationalCanonicalClassAbove b cutoff := by
  apply Classical.byContradiction
  intro excluded
  obtain ⟨e,finite⟩ := canonicalLowerCongruenceThreshold_finite_of_rational_exclusion b knot cutoff excluded
  have lower := (canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff base).mp modular
  have exponent : base+1 ≤ e := by
    simpa only [finite,TwoPowerCongruence.Allows] using
      (canonicalLowerCongruenceThreshold_spec b knot cutoff (base+1)).mp lower
  have order := orderBound e finite exponent
  have compare := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) exponent
  exact (Nat.not_le_of_lt small) (Nat.le_trans compare order)

/-- A congruence lift also lifts rationally if each source reaches at most
two surviving targets and the modulus exceeds the target count per block. -/
theorem rationalCanonicalClassAbove_of_pruned_incidence (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (k : Nat) (incidence : canonicalLowerPrunedActiveMaxColumnSupport b cutoff ≤ 2)
    (count : canonicalLowerPrunedActiveTargetCount b cutoff < 2^(k+1))
    (modular : canonicalAboveModTwoPower b cutoff (k+1)) : rationalCanonicalClassAbove b cutoff :=
  rationalCanonicalClassAbove_of_lower_order_bound b knot cutoff k _ count
    (fun e finite started => canonicalLowerCongruenceThreshold_pruned_incidence_order_bound
      b cutoff incidence e finite (by omega)) modular

/-- After signed pair collapse, an incidence check lifts a canonical
congruence rationally when its modulus exceeds the target count. -/
theorem rationalCanonicalClassAbove_of_signedPair_incidence (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (base : Nat)
    (checked : (canonicalLowerSignedPairIncidenceProfile b cutoff (base+1)).checked = true)
    (count : (canonicalLowerSignedPairIncidenceProfile b cutoff (base+1)).maxTargets < 2^(base+1))
    (modular : canonicalAboveModTwoPower b cutoff (base+1)) : rationalCanonicalClassAbove b cutoff :=
  rationalCanonicalClassAbove_of_lower_order_bound b knot cutoff base _ count
    (canonicalLowerCongruenceThreshold_signedPair_incidence_order_bound b cutoff base checked) modular

/-- The signed row check lifts a canonical congruence rationally when the
modulus exceeds the absolute target weight of each active component. -/
theorem rationalCanonicalClassAbove_of_signedRow_incidence (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (base : Nat)
    (checked : (canonicalLowerSignedRowIncidenceProfile b cutoff (base+1)).checked = true)
    (weight : (canonicalLowerSignedRowIncidenceProfile b cutoff (base+1)).maxTargetWeight < 2^(base+1))
    (modular : canonicalAboveModTwoPower b cutoff (base+1)) : rationalCanonicalClassAbove b cutoff :=
  rationalCanonicalClassAbove_of_lower_order_bound b knot cutoff base _ weight
    (canonicalLowerCongruenceThreshold_signedRow_incidence_weight_bound b cutoff base checked) modular

/-- A congruence lifts rationally if the combined check passes and the
modulus exceeds the absolute target weight of each active component. -/
theorem rationalCanonicalClassAbove_of_combinedSigned_incidence (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (base : Nat)
    (checked : (canonicalLowerCombinedSignedIncidenceProfile b cutoff (base+1)).checked = true)
    (weight : (canonicalLowerCombinedSignedIncidenceProfile b cutoff (base+1)).maxTargetWeight < 2^(base+1))
    (modular : canonicalAboveModTwoPower b cutoff (base+1)) : rationalCanonicalClassAbove b cutoff :=
  rationalCanonicalClassAbove_of_lower_order_bound b knot cutoff base _ weight
    (canonicalLowerCongruenceThreshold_combinedSigned_incidence_weight_bound b cutoff base checked) modular

/-- An incidence check on the saturated system gives a rational lift
when the modulus exceeds its absolute target weight. -/
theorem rationalCanonicalClassAbove_of_saturated_incidence (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (base : Nat)
    (checked : (canonicalLowerSaturatedIncidenceProfile b cutoff (base+1)).checked = true)
    (weight : (canonicalLowerSaturatedIncidenceProfile b cutoff (base+1)).maxTargetWeight < 2^(base+1))
    (modular : canonicalAboveModTwoPower b cutoff (base+1)) : rationalCanonicalClassAbove b cutoff :=
  rationalCanonicalClassAbove_of_lower_order_bound b knot cutoff base _ weight
    (canonicalLowerCongruenceThreshold_saturated_incidence_weight_bound b cutoff base checked) modular

/-- A lower congruence lifts rationally if the affine incidence check passes
and its modulus exceeds the reduced target weight. -/
theorem rationalCanonicalClassAbove_of_affine_incidence (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (base : Nat)
    (checked : (canonicalLowerAffineIncidenceProfile b cutoff (base+1)).checked = true)
    (weight : (canonicalLowerAffineIncidenceProfile b cutoff (base+1)).maxTargetWeight < 2^(base+1))
    (modular : canonicalAboveModTwoPower b cutoff (base+1)) : rationalCanonicalClassAbove b cutoff := by
  apply rationalCanonicalClassAbove_of_lower_order_bound b knot cutoff base _ weight _ modular
  intro e finite started
  exact TwoPowerCongruence.CongruenceSystem.threshold_affine_incidence_weight_bound
    (canonicalLowerSystem b cutoff) base checked e ((canonicalLowerSystem_threshold b cutoff).trans finite) started

/-- A lower congruence lifts rationally when the normalized incidence check passes
and its target weight is below the modulus. -/
theorem rationalCanonicalClassAbove_of_normalized_incidence (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (base : Nat)
    (checked : (canonicalLowerNormalizedIncidenceProfile b cutoff (base+1)).checked = true)
    (weight : (canonicalLowerNormalizedIncidenceProfile b cutoff (base+1)).maxTargetWeight < 2^(base+1))
    (modular : canonicalAboveModTwoPower b cutoff (base+1)) : rationalCanonicalClassAbove b cutoff := by
  have lower := (canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff base).mp modular
  exact (rationalCanonicalClassAbove_iff_lower_solution b knot cutoff).mpr
    ((canonicalLowerSystem b cutoff).rationallySoluble_of_normalized_incidence base checked weight
      ((canonicalLowerBoundaryModTwoPower_iff_lower_system b knot cutoff (base+1)).mp lower))

/-- Sparse column contractions certify a rational lift when their residual targets
are smaller in absolute value than the modulus of the lower congruence. -/
theorem rationalCanonicalClassAbove_of_pair_contraction (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (base : Nat)
    (checked : checkCanonicalLowerPairContraction b cutoff (base+1) = true)
    (modular : canonicalAboveModTwoPower b cutoff (base+1)) : rationalCanonicalClassAbove b cutoff := by
  let original := canonicalLowerSystem b cutoff
  let system := original.saturateNormalizedColumns
  let final := TwoPowerCongruence.contractPairColumns system.matrix system.target
  have lower := (canonicalAboveModTwoPower_iff_lowerBoundary b knot cutoff base).mp modular
  have input := (canonicalLowerBoundaryModTwoPower_iff_lower_system b knot cutoff (base+1)).mp lower
  have allowed : TwoPowerCongruence.Allows original.threshold (base+1) :=
    (TwoPowerCongruence.threshold_valid _ _ _ _ _).mp input
  have reduced := (TwoPowerCongruence.threshold_valid (base+1) _ _ system.matrix system.target).mpr
    (original.saturateNormalizedColumns_allows (base+1) allowed)
  change ((final.hasZeroMatrix && decide (final.maxTargetWeight < 2^(base+1))) ||
    system.checkActivePairContractions (base+1)) = true at checked
  have rational : system.RationallySoluble := by
    rcases Bool.or_eq_true_iff.mp checked with whole | blocks
    · have tests := Bool.and_eq_true_iff.mp whole
      have solution := TwoPowerCongruence.rationallySoluble_of_pairContraction system.matrix system.target
        (base+1) reduced tests.1 (of_decide_eq_true tests.2)
      simpa only [TwoPowerCongruence.CongruenceSystem.RationallySoluble,TwoPowerCongruence.RationalValid,
        List.mem_finRange,true_implies] using solution
    · exact system.rationallySoluble_of_checkActivePairContractions (base+1) reduced blocks
  exact (rationalCanonicalClassAbove_iff_lower_solution b knot cutoff).mpr
    (original.saturateNormalizedColumns_rationallySoluble_iff.mp rational)

private theorem rank_five_width_four_filtration_agreement_of_oriented_lift
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (lift : ∀ c : Braid, IsKnot c → (c = b ∨ c = MirrorCube.mirror b) →
      Reduction.canonicalClassAbove c 2 → rationalCanonicalClassAbove c 2) :
    ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  apply Classical.byContradiction
  intro disagreement
  obtain ⟨c,knotC,orientation,_,_,_,level,threshold,_,_⟩ :=
    (rank_five_width_four_discrepancy_iff_positive_orientation b knot unit rank ten lo bounds).mp disagreement
  have high := (rationalCanonicalClassAbove_iff c knotC 2).mp
    (lift c knotC orientation ((threshold 2).mpr (Int.le_refl _)))
  rw [level] at high
  omega

/-- In the narrow rank-five setting, verifying the sparse zero-target
condition at cutoff two in both orientations yields filtration agreement. -/
theorem rank_five_width_four_filtration_agreement_of_pruned_zero_target_single_sources
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (checked : checkCanonicalLowerPrunedZeroTargetSingleSourceRows b 2 = true)
    (checkedMirror : checkCanonicalLowerPrunedZeroTargetSingleSourceRows (MirrorCube.mirror b) 2 = true) :
    ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  apply rank_five_width_four_filtration_agreement_of_oriented_lift b knot unit rank ten lo bounds
  intro c knotC orientation binary
  have checkedC : checkCanonicalLowerPrunedZeroTargetSingleSourceRows c 2 = true :=
    orientation.elim (fun h => h.symm ▸ checked) (fun h => h.symm ▸ checkedMirror)
  exact rationalCanonicalClassAbove_of_pruned_zero_target_single_sources c knotC 2 checkedC binary

/-- In rank five within diagonal width four, the signed pair check
at cutoff two in both orientations yields filtration agreement. -/
theorem rank_five_width_four_filtration_agreement_of_pruned_balanced_separated_zero_target_pairs
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (checked : checkCanonicalLowerPrunedBalancedSeparatedZeroTargetPairs b 2 = true)
    (checkedMirror :
      checkCanonicalLowerPrunedBalancedSeparatedZeroTargetPairs (MirrorCube.mirror b) 2 = true) :
    ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  apply rank_five_width_four_filtration_agreement_of_oriented_lift b knot unit rank ten lo bounds
  intro c knotC orientation binary
  have checkedC : checkCanonicalLowerPrunedBalancedSeparatedZeroTargetPairs c 2 = true :=
    orientation.elim (fun h => h.symm ▸ checked) (fun h => h.symm ▸ checkedMirror)
  exact rationalCanonicalClassAbove_of_pruned_balanced_separated_zero_target_pairs c knotC 2 checkedC binary

/-- For narrow rank five within diagonal width four, the two incidence
counts at cutoff two in each orientation certify filtration agreement. -/
theorem rank_five_width_four_filtration_agreement_of_pruned_incidence
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (checked : canonicalLowerPrunedActiveMaxColumnSupport b 2 ≤ 2 ∧ canonicalLowerPrunedActiveTargetCount b 2 ≤ 1)
    (checkedMirror : canonicalLowerPrunedActiveMaxColumnSupport (MirrorCube.mirror b) 2 ≤ 2 ∧
      canonicalLowerPrunedActiveTargetCount (MirrorCube.mirror b) 2 ≤ 1) :
    ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  apply rank_five_width_four_filtration_agreement_of_oriented_lift b knot unit rank ten lo bounds
  intro c knotC orientation binary
  obtain ⟨incidence,count⟩ : canonicalLowerPrunedActiveMaxColumnSupport c 2 ≤ 2 ∧
      canonicalLowerPrunedActiveTargetCount c 2 ≤ 1 :=
    orientation.elim (fun h => h.symm ▸ checked) (fun h => h.symm ▸ checkedMirror)
  exact rationalCanonicalClassAbove_of_pruned_incidence c knotC 2 0 incidence (by omega)
    ((canonicalAboveModTwoPower_one_iff c knotC 2).mpr binary)

/-- The signed pair incidence checks at cutoff two in the two
orientations certify filtration agreement in the narrow rank-five case. -/
theorem rank_five_width_four_filtration_agreement_of_signedPair_incidence
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (checked : (canonicalLowerSignedPairIncidenceProfile b 2 1).checked = true ∧
      (canonicalLowerSignedPairIncidenceProfile b 2 1).maxTargets ≤ 1)
    (checkedMirror : (canonicalLowerSignedPairIncidenceProfile (MirrorCube.mirror b) 2 1).checked = true ∧
      (canonicalLowerSignedPairIncidenceProfile (MirrorCube.mirror b) 2 1).maxTargets ≤ 1) :
    ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  apply rank_five_width_four_filtration_agreement_of_oriented_lift b knot unit rank ten lo bounds
  intro c knotC orientation binary
  obtain ⟨incidence,count⟩ : (canonicalLowerSignedPairIncidenceProfile c 2 1).checked = true ∧
      (canonicalLowerSignedPairIncidenceProfile c 2 1).maxTargets ≤ 1 :=
    orientation.elim (fun h => h.symm ▸ checked) (fun h => h.symm ▸ checkedMirror)
  exact rationalCanonicalClassAbove_of_signedPair_incidence c knotC 2 0 incidence
    (by change (canonicalLowerSignedPairIncidenceProfile c 2 1).maxTargets < 2; omega)
    ((canonicalAboveModTwoPower_one_iff c knotC 2).mpr binary)

/-- The affine incidence checks in both orientations certify filtration
agreement for a unit-Jones knot of rank five and diagonal width at most four. -/
theorem rank_five_width_four_filtration_agreement_of_affine_incidence
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (checked : ∀ c, (c = b ∨ c = MirrorCube.mirror b) →
      (canonicalLowerAffineIncidenceProfile c 2 1).checked = true ∧
      (canonicalLowerAffineIncidenceProfile c 2 1).maxTargetWeight < 2) :
    ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  apply rank_five_width_four_filtration_agreement_of_oriented_lift b knot unit rank ten lo bounds
  intro c knotC orientation binary
  obtain ⟨incidence,weight⟩ := checked c orientation
  exact rationalCanonicalClassAbove_of_affine_incidence c knotC 2 0 incidence weight
    ((canonicalAboveModTwoPower_one_iff c knotC 2).mpr binary)

/-- The normalized incidence checks in both orientations certify filtration
agreement for a unit-Jones knot of rank five and diagonal width at most four. -/
theorem rank_five_width_four_filtration_agreement_of_normalized_incidence
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (checked : ∀ c, (c = b ∨ c = MirrorCube.mirror b) →
      (canonicalLowerNormalizedIncidenceProfile c 2 1).checked = true ∧
      (canonicalLowerNormalizedIncidenceProfile c 2 1).maxTargetWeight < 2) :
    ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  apply rank_five_width_four_filtration_agreement_of_oriented_lift b knot unit rank ten lo bounds
  intro c knotC orientation binary
  obtain ⟨incidence,weight⟩ := checked c orientation
  exact rationalCanonicalClassAbove_of_normalized_incidence c knotC 2 0 incidence weight
    ((canonicalAboveModTwoPower_one_iff c knotC 2).mpr binary)

/-- Sparse contractions in both orientations certify filtration agreement
for a unit-Jones knot of rank five and diagonal width at most four. -/
theorem rank_five_width_four_filtration_agreement_of_pair_contraction
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (checked : ∀ c, (c = b ∨ c = MirrorCube.mirror b) → checkCanonicalLowerPairContraction c 2 1 = true) :
    ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  apply rank_five_width_four_filtration_agreement_of_oriented_lift b knot unit rank ten lo bounds
  intro c knotC orientation binary
  exact rationalCanonicalClassAbove_of_pair_contraction c knotC 2 0 (checked c orientation)
    ((canonicalAboveModTwoPower_one_iff c knotC 2).mpr binary)

/-- In the positive scalar discrepancy, the computed threshold is
the exponent of the cyclic two-primary upper cohomology. -/
theorem positive_upper_order_of_congruenceThreshold (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ (e : Nat) (g : State b.word → Int), canonicalLowerCongruenceThreshold b 2 = some e ∧
      0 < e ∧ IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^e ∣ m := by
  obtain ⟨k,g,cycle,period,profile⟩ :=
    positive_upper_canonical_lower_congruence_profile b knot unit table ten binary rational
  have computed := (canonicalLowerCongruenceThreshold_eq_some_iff b knot 2 (k+1)).mpr
    ⟨(profile (k+1)).mpr (Nat.le_refl _), fun h => (Nat.not_succ_le_self (k+1)) ((profile (k+2)).mp h)⟩
  exact ⟨k+1,g,computed,by omega,cycle,period⟩

/-- A rank-five filtration discrepancy has an active lower block with a
surviving dense column or a residual divisible by its exceptional order. -/
theorem rank_five_width_four_discrepancy_active_contraction_obstruction
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (discrepancy : ¬ ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p) :
    ∃ (c : Braid), IsKnot c ∧ (c = b ∨ c = MirrorCube.mirror b) ∧
      ∃ (e : Nat) (g : State c.word → Int), canonicalLowerCongruenceThreshold c 2 = some e ∧
        0 < e ∧ IntegralUpperCycleInDegree 2 1 g ∧
        (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^e ∣ m) ∧
        let system := (canonicalLowerSystem c 2).saturateNormalizedColumns
        ∃ B ∈ TwoPowerCongruence.activeSupportBlocks system.matrix system.target,
          ¬ (system.supportBlock B).RationallySoluble ∧
          let block := system.supportBlock B
          let final := system.contractSupportBlock B
          (∃ s, 3 ≤ (final.rows.filter (fun i => final.matrix i s != 0)).length) ∨
            ∃ i ∈ final.rows, final.target i ≠ 0 ∧ (2 : Int)^e ∣ final.target i ∧
              ∃ w, TwoPowerCongruence.RationalValid (List.finRange block.rowCount) block.matrix block.target (.inr w) ∧
                TwoPowerCongruence.dot (List.finRange block.rowCount) w block.target = final.target i := by
  obtain ⟨c,knotC,orientation,unitC,tenC,table,level,binary,_,_⟩ :=
    (rank_five_width_four_discrepancy_iff_positive_orientation b knot unit rank ten lo bounds).mp discrepancy
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold c knotC unitC table tenC binary level
  refine ⟨c,knotC,orientation,e,g,finite,positive,cycle,period,?_⟩
  let original := canonicalLowerSystem c 2
  let system := original.saturateNormalizedColumns
  have lower := ((canonicalLowerCongruenceThreshold_eq_some_iff c knotC 2 e).mp finite).1
  have input := (canonicalLowerBoundaryModTwoPower_iff_lower_system c knotC 2 e).mp lower
  have allowed : TwoPowerCongruence.Allows original.threshold e :=
    (TwoPowerCongruence.threshold_valid _ _ _ _ _).mp input
  have reduced := (TwoPowerCongruence.threshold_valid e _ _ system.matrix system.target).mpr
    (original.saturateNormalizedColumns_allows e allowed)
  apply system.active_pair_contraction_obstruction e reduced
  intro solution
  have lift := (rationalCanonicalClassAbove_iff_lower_solution c knotC 2).mpr
    (original.saturateNormalizedColumns_rationallySoluble_iff.mp solution)
  have above := (rationalCanonicalClassAbove_iff c knotC 2).mp lift
  rw [level] at above
  omega

/-- At the exceptional order, an active block has an exact residual witness
or retains a dense or even column after all odd sparse pivots are exhausted. -/
theorem rank_five_width_four_discrepancy_active_odd_contraction_obstruction
    (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (discrepancy : ¬ ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p) :
    ∃ (c : Braid), IsKnot c ∧ (c = b ∨ c = MirrorCube.mirror b) ∧
      ∃ (e : Nat) (g : State c.word → Int), canonicalLowerCongruenceThreshold c 2 = some e ∧
        0 < e ∧ IntegralUpperCycleInDegree 2 1 g ∧
        (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^e ∣ m) ∧
        let system := (canonicalLowerSystem c 2).saturateDuplicateColumns
        ∃ B ∈ TwoPowerCongruence.activeSupportBlocks system.matrix system.target,
          let block := system.supportBlock B
          let final := system.contractOddSupportBlock B
          block.threshold = some e ∧
            ((∃ i ∈ final.rows, (2 : Int)^e ∣ final.target i ∧ ¬ (2 : Int)^(e+1) ∣ final.target i ∧
                ∃ w, TwoPowerCongruence.RationalValid (List.finRange block.rowCount) block.matrix block.target (.inr w) ∧
                  TwoPowerCongruence.dot (List.finRange block.rowCount) w block.target = final.target i) ∨
              ∃ s, (∃ i ∈ final.rows, final.matrix i s ≠ 0) ∧
                (3 ≤ (final.rows.filter (fun i => final.matrix i s != 0)).length ∨
                  ∀ i ∈ final.rows, final.matrix i s % 2 = 0)) := by
  obtain ⟨c,knotC,orientation,unitC,tenC,table,level,binary,_,_⟩ :=
    (rank_five_width_four_discrepancy_iff_positive_orientation b knot unit rank ten lo bounds).mp discrepancy
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold c knotC unitC table tenC binary level
  refine ⟨c,knotC,orientation,e,g,finite,positive,cycle,period,?_⟩
  exact (canonicalLowerSystem c 2).saturateDuplicateColumns.active_odd_pair_contraction_exact_obstruction e
    ((canonicalLowerSystem c 2).saturateDuplicateColumns_threshold.trans
      ((canonicalLowerSystem_threshold c 2).trans finite))

/-- If the active contraction check passes at modulus four, a positive
rank-five discrepancy has exceptional order two. -/
theorem positive_upper_order_two_of_pair_contraction (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (checked : checkCanonicalLowerPairContraction b 2 2 = true) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  have atMost : e ≤ 1 := by
    apply Nat.le_of_not_gt
    intro large
    have lower := (canonicalLowerCongruenceThreshold_spec b knot 2 2).mpr (by
      rw [finite]
      exact large)
    have modular := (canonicalAboveModTwoPower_iff_lowerBoundary b knot 2 1).mpr lower
    have lift := rationalCanonicalClassAbove_of_pair_contraction b knot 2 1 checked modular
    have above := (rationalCanonicalClassAbove_iff b knot 2).mp lift
    rw [rational] at above
    omega
  have one : e = 1 := by omega
  exact ⟨g,cycle,by simpa only [one,Int.pow_one] using period⟩

/-- Single-source lower rows force order two in the positive
width-four discrepancy. -/
theorem positive_upper_order_two_of_single_source_rows (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (single : checkCanonicalLowerSingleSourceRows b 2 = true) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  have atMost : e ≤ 1 := by
    apply Nat.le_of_not_gt
    intro two
    obtain ⟨t,ht,s,hs,u,hu,distinct,first,second⟩ :=
      canonicalLowerCongruenceThreshold_has_overlapping_sources b 2 e finite two
    exact distinct (canonicalLower_no_overlap_of_single_source_rows b 2 single t ht s hs u hu first second)
  have one : e = 1 := by omega
  exact ⟨g,cycle,by simpa only [one,Int.pow_one] using period⟩

/-- The positive exceptional order is two if each component
meeting the canonical vector has at most one source. -/
theorem positive_upper_order_two_of_single_source_components (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (single : canonicalLowerActiveSourceCount b 2 ≤ 1) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  have bound := Nat.le_trans (canonicalLowerCongruenceThreshold_active_exponent_bound b 2 e finite)
    (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) single)
  have one : e = 1 := by omega
  exact ⟨g,cycle,by simpa only [one,Int.pow_one] using period⟩

/-- The exceptional order is two if each active component left after
unit leaf pruning has at most one source. -/
theorem positive_upper_order_two_after_leaf_pruning (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (single : canonicalLowerPrunedActiveSourceCount b 2 ≤ 1) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  have bound := Nat.le_trans (canonicalLowerCongruenceThreshold_pruned_exponent_bound b 2 e finite)
    (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) single)
  have one : e = 1 := by omega
  exact ⟨g,cycle,by simpa only [one,Int.pow_one] using period⟩

/-- With at most two sources per surviving active block, the
positive exceptional order is two. -/
theorem positive_upper_order_two_of_two_sources_after_leaf_pruning (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (width : canonicalLowerPrunedActiveSourceCount b 2 ≤ 2) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  have bound := canonicalLowerCongruenceThreshold_pruned_le_one b 2 e width finite
  have one : e = 1 := by omega
  exact ⟨g,cycle,by simpa only [one,Int.pow_one] using period⟩

/-- The positive exceptional order is two if sources in active blocks
reach at most two targets and each such block has at most three
nonzero canonical coordinates. -/
theorem positive_upper_order_two_of_pruned_incidence (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (incidence : canonicalLowerPrunedActiveMaxColumnSupport b 2 ≤ 2)
    (count : canonicalLowerPrunedActiveTargetCount b 2 ≤ 3) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  have bound := Nat.le_trans
    (canonicalLowerCongruenceThreshold_pruned_incidence_order_bound b 2 incidence e finite positive) count
  have one : e = 1 := by
    suffices ¬ 2 ≤ e by omega
    intro two
    have four : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) two
    omega
  exact ⟨g,cycle,by simpa only [one,Int.pow_one] using period⟩

/-- The mod-four incidence check after signed pair collapse forces order
two in the positive discrepancy when active components have at most
three nonzero targets. -/
theorem positive_upper_order_two_of_signedPair_incidence (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (checked : (canonicalLowerSignedPairIncidenceProfile b 2 2).checked = true)
    (count : (canonicalLowerSignedPairIncidenceProfile b 2 2).maxTargets ≤ 3) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  have one : e = 1 := by
    suffices ¬ 2 ≤ e by omega
    intro two
    have bound := canonicalLowerCongruenceThreshold_signedPair_incidence_order_bound b 2 1 checked e finite two
    change 2^e ≤ (canonicalLowerSignedPairIncidenceProfile b 2 2).maxTargets at bound
    have four : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) two
    omega
  exact ⟨g,cycle,by simpa only [one,Int.pow_one] using period⟩

/-- The positive exceptional order is two if each active block reduces
to one variable and each signed pair class has at most three sources. -/
theorem positive_upper_order_two_of_small_signedPair_classes (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (width : canonicalLowerSignedPairActiveSourceCount b 2 ≤ 1)
    (size : canonicalLowerSignedPairMaxClassSize b 2 ≤ 3) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  have bound := Nat.le_trans
    (canonicalLowerCongruenceThreshold_signedPair_order_bound b 2 width e finite positive) size
  have one : e = 1 := by
    suffices ¬ 2 ≤ e by omega
    intro two
    have four : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) two
    omega
  exact ⟨g,cycle,by simpa only [one,Int.pow_one] using period⟩

/-- With at most two reduced variables in each active component, the
signed pair class sizes bound the exceptional two-primary order. -/
theorem positive_upper_order_bound_for_two_signedPair_columns (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (width : canonicalLowerSignedPairActiveSourceCount b 2 ≤ 2) :
    ∃ (e : Nat) (g : State b.word → Int), 0 < e ∧
      2^e ≤ canonicalLowerSignedPairTwoColumnOrderBound b 2 ∧ IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^e ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  exact ⟨e,g,positive,
    canonicalLowerCongruenceThreshold_signedPair_two_column_order_bound b 2 width e finite positive,
    cycle,period⟩

/-- Separated pair relations force the positive exceptional order
to be two, regardless of the total number of surviving sources. -/
theorem positive_upper_order_two_of_pruned_separated_zero_target_pairs (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (checked : checkCanonicalLowerPrunedSeparatedZeroTargetPairs b 2 = true) :
    ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
      ∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ 2 ∣ m := by
  obtain ⟨e,g,finite,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  have below : ¬ 2 ≤ e := by
    intro two
    have none := canonicalLowerCongruenceThreshold_none_of_pruned_separated_zero_target_pairs b 2 checked
      (by simpa only [finite,TwoPowerCongruence.Allows] using two)
    rw [finite] at none
    contradiction
  have one : e = 1 := by omega
  exact ⟨g,cycle,by simpa only [one,Int.pow_one] using period⟩

end Jones.Khovanov.RationalBarNatan
