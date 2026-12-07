import Proofs.BarNatanStabilizationVertical
import Proofs.BarNatanMarkedMultiplication
import Proofs.BarNatanMirrorFiltration

/-! Right Markov stabilization preserves the canonical quantum filtration. -/

namespace Jones.Khovanov.StabilizationColors

open ConcreteCube ComponentGraph ResolutionComponents ChainBasis Pivot
open Linearization (sum sum_congr sum_false sum_xor sum_cons sum_nil)
open BarNatanConjugation BarNatanLocalAlgebra
open BarNatanBasisChange (changeCube changeCube_involutive)
open BarNatan (differential downFlag setState)

variable {n : Nat}

private abbrev coeff := BarNatanBasisChange.coefficient

/-- In the idempotent basis, sum both vertical extensions. After changing
basis this reads the coefficient of X on the new circle. -/
def traceVector (w : BraidWord n) (v : Vector (State (rightWord w .positive))) : Vector (State w) :=
  fun s => v (vertical w .positive s false) ^^ v (vertical w .positive s true)

private theorem traceVector_chain (w : BraidWord n) (v : Vector (State (rightWord w .positive))) :
    traceVector w (differential v) = differential (traceVector w v) := by
  funext s
  have atVertical (b : Bool) :
      differential v (vertical w .positive s b) = sum (List.finRange w.length) (fun i =>
        downFlag s i && v (vertical w .positive (setState s i false) b)) := by
    let d : Data w := ⟨s,b,false,fun eq => (Bool.false_ne_true eq).elim⟩
    change differential v (stabilize w .positive d) = _
    rw [differential_stabilize]
    have off : downFlag (stabilize w .positive d) (lastIndex w .positive) = false := by
      rw [downFlag, stabilize_last_bit]
      rfl
    rw [off, Bool.false_and, Bool.xor_false]
    rfl
  unfold traceVector
  rw [atVertical, atVertical, ← sum_xor]
  unfold differential
  apply sum_congr
  intro i _
  exact (Bool.and_xor_distrib_left _ _ _).symm

private theorem trace_changeCube (w : BraidWord n) (v : Vector (State (rightWord w .positive))) :
    traceVector w (changeCube v) = changeCube (fun s => v (vertical w .positive s true)) := by
  funext t
  have atVertical (extra : Bool) : changeCube v (vertical w .positive t extra) =
      sum (fiber w t.bits) (fun s =>
        ((v (vertical w .positive s false) && (coeff s.labels t.labels && changeBasis false extra)) ^^
          (v (vertical w .positive s true) && (coeff s.labels t.labels && changeBasis true extra)))) := by
    rw [changeCube_eq_transform, transform, sum_vertical_fiber]
    apply sum_congr
    intro s hs
    change ((v (vertical w .positive s false) && BarNatanBasisChange.coefficient
        (vertical w .positive s false).labels (vertical w .positive t extra).labels) ^^
      (v (vertical w .positive s true) && BarNatanBasisChange.coefficient
        (vertical w .positive s true).labels (vertical w .positive t extra).labels)) = _
    rw [coefficient_vertical .positive (mem_fiber.mp hs) false extra,
      coefficient_vertical .positive (mem_fiber.mp hs) true extra]
  rw [traceVector, atVertical, atVertical, ← sum_xor, changeCube_eq_transform]
  apply sum_congr
  intro s _
  simp [changeBasis]

/-- The positive stabilization inclusion after converting back to monomials. -/
def extendMonomial (w : BraidWord n) (v : Vector (State w)) : Vector (State (rightWord w .positive)) :=
  changeCube (extendVector w .positive (changeCube v))

/-- The positive stabilization retraction after converting back to monomials. -/
def restrictMonomial (w : BraidWord n) (v : Vector (State (rightWord w .positive))) : Vector (State w) :=
  changeCube (traceVector w (changeCube v))

private theorem restrictMonomial_X (w : BraidWord n) (v : Vector (State (rightWord w .positive))) :
    restrictMonomial w v = fun s => v (vertical w .positive s true) := by
  rw [restrictMonomial, trace_changeCube, changeCube_involutive]

private theorem extendVector_vertical (w : BraidWord n) (v : Vector (State w)) (s : State w) (b : Bool) :
    extendVector w .positive v (vertical w .positive s b) = ((b == !s.color (0,n)) && v s) := by
  unfold vertical extendVector
  rw [recover_stabilize]
  rfl

private theorem extendMonomial_vertical (w : BraidWord n) (v : Vector (State w)) (s : State w) (b : Bool) :
    extendMonomial w v (vertical w .positive s b) = if b then v s else multiplyAt (0,n) v s := by
  unfold extendMonomial
  rw [changeCube_eq_transform (extendVector w .positive (changeCube v)), transform, sum_vertical_fiber]
  have eval (t : State w) (ht : t ∈ fiber w s.bits) :
      ((extendVector w .positive (changeCube v) (vertical w .positive t false) &&
          coeff (vertical w .positive t false).labels (vertical w .positive s b).labels) ^^
        (extendVector w .positive (changeCube v) (vertical w .positive t true) &&
          coeff (vertical w .positive t true).labels (vertical w .positive s b).labels)) =
      ((changeBasis (!t.color (0,n)) b && changeCube v t) && coeff t.labels s.labels) := by
    change ((extendVector w .positive (changeCube v) (vertical w .positive t false) &&
        BarNatanBasisChange.coefficient (vertical w .positive t false).labels (vertical w .positive s b).labels) ^^
      (extendVector w .positive (changeCube v) (vertical w .positive t true) &&
        BarNatanBasisChange.coefficient (vertical w .positive t true).labels (vertical w .positive s b).labels)) = _
    rw [extendVector_vertical, extendVector_vertical, coefficient_vertical .positive (mem_fiber.mp ht) false b,
      coefficient_vertical .positive (mem_fiber.mp ht) true b]
    cases h : t.color (0,n) <;> cases b <;>
      simp [changeBasis, Bool.and_comm]
  rw [sum_congr eval]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    unfold multiplyAt
    rw [changeCube_eq_transform (fun m => m.color (0,n) && changeCube v m)]
    apply sum_congr
    intro t _
    cases h : t.color (0,n) <;> simp [h,changeBasis]
  | true =>
    simp only [changeBasis, Bool.or_true, Bool.true_and, ite_true]
    exact (congrFun (changeCube_eq_transform (changeCube v)) s).symm.trans
      (congrFun (changeCube_involutive v) s)

private theorem extendMonomial_capCup (w : BraidWord n) (v : Vector (State w))
    (t : State (rightWord w .positive)) (cup : (recover w .positive t).cup = true) : extendMonomial w v t = false := by
  unfold extendMonomial
  rw [changeCube_eq_transform, transform, ← sum_false (fiber (rightWord w .positive) t.bits)]
  apply sum_congr
  intro s hs
  have hc : (recover w .positive s).cup = true := by
    rw [recover_cup, mem_fiber.mp hs, ← recover_cup, cup]
  simp only [extendVector, selected, hc, Bool.not_true, Bool.false_and]

private theorem restrict_filtered (w : BraidWord n) {q : Int}
    {v : Vector (State (rightWord w .positive))} (h : quantumFiltered q v) : quantumFiltered q (restrictMonomial w v) := by
  rw [restrictMonomial_X]
  intro t below
  apply h
  rw [vertical_quantum_positive]
  simpa using below

theorem extendMonomial_filtered (w : BraidWord n) {q : Int} {v : Vector (State w)}
    (h : quantumFiltered q v) : quantumFiltered q (extendMonomial w v) := by
  intro t below
  let d := recover w .positive t
  by_cases cup : d.cup = true
  · exact extendMonomial_capCup w v t cup
  · have eq : t = vertical w .positive d.source d.extra := by
      rw [← stabilize_recover w .positive t]
      exact congrArg (stabilize w .positive) (data_ext d _ rfl rfl (Bool.eq_false_iff.mpr cup))
    rw [eq, extendMonomial_vertical]
    have low : (vertical w .positive d.source d.extra).bidegree.2 < q := eq ▸ below
    rw [vertical_quantum_positive] at low
    cases e : d.extra
    · have grid : (0,n) ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.le_refl _⟩
      exact multiplyAt_filtration grid h _ (by simp only [e, Bool.false_eq_true, ite_false] at low; omega)
    · exact h d.source (by simpa [e] using low)

private theorem monomial_to_idempotent {w : BraidWord n} (v : Vector (State w)) :
    changeCube ((monomialComplex w).d v) = differential (changeCube v) := intertwines_differential v

private theorem idempotent_to_monomial {w : BraidWord n} (v : Vector (State w)) :
    (monomialComplex w).d (changeCube v) = changeCube (differential v) := by
  have h := conjugates_differential (changeCube v)
  rw [changeCube_involutive] at h
  exact h.symm

private theorem restrictMonomial_chain (w : BraidWord n) (v : Vector (State (rightWord w .positive))) :
    restrictMonomial w ((monomialComplex (rightWord w .positive)).d v) =
      (monomialComplex w).d (restrictMonomial w v) := by
  unfold restrictMonomial
  rw [monomial_to_idempotent, traceVector_chain, idempotent_to_monomial]

private theorem extendMonomial_chain (w : BraidWord n) (v : Vector (State w)) :
    extendMonomial w ((monomialComplex w).d v) =
      (monomialComplex (rightWord w .positive)).d (extendMonomial w v) := by
  unfold extendMonomial
  rw [monomial_to_idempotent, ← extendVector_chain, idempotent_to_monomial]

open BarNatanColoring (canonical canonical_forced)
open Reduction (canonicalClassAbove)

/-- The right stabilization in the Markov presentation. -/
def rightBraid (b : Braid) (sign : Sign) : Braid := ⟨b.gaps+1, rightWord b.word sign⟩

theorem rightBraid_step (b : Braid) (sign : Sign) : MarkovStep b (rightBraid b sign) := by
  cases b
  exact MarkovStep.stabilize _ sign

@[simp] theorem rightBraid_knot (b : Braid) (sign : Sign) : IsKnot (rightBraid b sign) ↔ IsKnot b := by
  have rows : (rightWord b.word sign).map (fun c => (c.index, Routing.crossed)) =
      (b.word.map (fun c => (c.index, Routing.crossed))).map StabilizationSmoothing.widenRow ++
        [(Fin.last b.gaps, Routing.crossed)] := by
    simp [rightWord, List.map_append, List.map_map, Function.comp_def, Crossing.widen,
      StabilizationSmoothing.widenRow]
  change componentCount ((rightWord b.word sign).map (fun c => (c.index, .crossed))) = 1 ↔
    componentCount (b.word.map (fun c => (c.index, .crossed))) = 1
  rw [rows, StabilizationSmoothing.componentCount_stabilize_crossed]

private theorem basisChange_zero (w : BraidWord n) : changeCube (zero : Vector (State w)) = zero := by
  funext t
  simp [changeCube_eq_transform, transform, zero]

private theorem changeCycle (w : BraidWord n) (v : (monomialComplex w).Cycle) :
    differential (changeCube v.val) = zero := by
  rw [← monomial_to_idempotent, v.property, basisChange_zero]

private theorem coefficient_on_cycle (b : Braid) (v : (monomialComplex b.word).Cycle) :
    monomialCoefficient b (Quotient.mk _ v) = changeCube v.val (canonical b.word) := rfl

private theorem class_of_coefficient_one (b : Braid) (knot : IsKnot b) (v : (monomialComplex b.word).Cycle)
    (h : changeCube v.val (canonical b.word) = true) : Quotient.mk _ v = monomialClass b true :=
  (monomialClass_coefficient b knot (Quotient.mk _ v)).symm.trans
    (congrArg (monomialClass b) ((coefficient_on_cycle b v).trans h))

private theorem trace_canonical (w : BraidWord n) (v : Vector (State (rightWord w .positive)))
    (cycle : differential v = zero) :
    traceVector w v (canonical w) = v (canonical (rightWord w .positive)) := by
  let s := canonical w
  let c := s.color (0,n)
  let d : Data w := ⟨s,c,true,fun _ => rfl⟩
  have matching : v (vertical w .positive s c) = false := by
    have onCap : differential v (stabilize w .positive d) = false := congrFun cycle _
    rw [differential_stabilize] at onCap
    have oldTerm : (sum (List.finRange w.length) (fun i =>
        downFlag d.source i && v (stabilize w .positive (setOld d i false)))) = false := by
      rw [← sum_false (List.finRange w.length)]
      apply sum_congr
      intro i _
      have free : BarNatanColoring.free w d.source.color i = false := canonical_forced w i
      simp [downFlag, free]
    have lastOn : downFlag (stabilize w .positive d) (lastIndex w .positive) = true := by
      rw [downFlag, stabilize_last_bit, free_last]
      change (true && (c == c)) = true
      simp
    have update : setState (stabilize w .positive d) (lastIndex w .positive) false = vertical w .positive s c :=
      setState_last w .positive d false rfl
    simpa only [oldTerm, lastOn, update, Bool.true_and, Bool.false_xor] using onCap
  rw [canonical_stabilize]
  change (v (vertical w .positive s false) ^^ v (vertical w .positive s true)) = v (vertical w .positive s (!c))
  cases hc : c <;> simp_all

private theorem restrictMonomial_canonical (b : Braid) (v : (monomialComplex (rightBraid b .positive).word).Cycle) :
    changeCube (restrictMonomial b.word v.val) (canonical b.word) =
      changeCube v.val (canonical (rightBraid b .positive).word) := by
  unfold restrictMonomial
  rw [changeCube_involutive]
  exact trace_canonical b.word _ (changeCycle _ v)

private theorem extendMonomial_canonical (b : Braid) (v : Vector (State b.word)) :
    changeCube (extendMonomial b.word v) (canonical (rightBraid b .positive).word) =
      changeCube v (canonical b.word) := by
  unfold extendMonomial
  rw [changeCube_involutive]
  change extendVector b.word .positive (changeCube v) (canonical (rightWord b.word .positive)) = _
  rw [canonical_stabilize]
  simp [extendVector, selected, forcedData]

/-- Right positive stabilization preserves every canonical filtration threshold. -/
theorem canonical_positive_stabilization (b : Braid) (knot : IsKnot b) (q : Int) :
    canonicalClassAbove (rightBraid b .positive) q ↔ canonicalClassAbove b q := by
  constructor
  · rintro ⟨v,hv,rep⟩
    let lowered : (monomialComplex b.word).Cycle := ⟨restrictMonomial b.word v.val, by
      have cycle : (monomialComplex (rightWord b.word .positive)).d v.val = zero := v.property
      calc
        _ = restrictMonomial b.word ((monomialComplex (rightWord b.word .positive)).d v.val) :=
          (restrictMonomial_chain b.word v.val).symm
        _ = restrictMonomial b.word zero := congrArg (restrictMonomial b.word) cycle
        _ = zero := by rw [restrictMonomial_X]; rfl⟩
    have h := (coefficient_on_cycle (rightBraid b .positive) v).symm.trans
      ((congrArg (monomialCoefficient (rightBraid b .positive)) rep).trans (monomialCoefficient_class _ true))
    exact ⟨lowered,restrict_filtered b.word hv,
      class_of_coefficient_one b knot lowered ((restrictMonomial_canonical b v).trans h)⟩
  · rintro ⟨v,hv,rep⟩
    let raised : (monomialComplex (rightBraid b .positive).word).Cycle := ⟨extendMonomial b.word v.val, by
      change (monomialComplex (rightWord b.word .positive)).d (extendMonomial b.word v.val) = zero
      rw [← extendMonomial_chain, v.property]
      unfold extendMonomial
      rw [basisChange_zero]
      have extendZero : extendVector b.word .positive zero = zero := by funext t; simp [extendVector,zero]
      rw [extendZero, basisChange_zero]⟩
    have h := (coefficient_on_cycle b v).symm.trans
      ((congrArg (monomialCoefficient b) rep).trans (monomialCoefficient_class _ true))
    exact ⟨raised,extendMonomial_filtered b.word hv,
      class_of_coefficient_one (rightBraid b .positive) ((rightBraid_knot b _).mpr knot) raised
        ((extendMonomial_canonical b v.val).trans h)⟩

private theorem mirror_rightBraid (b : Braid) (sign : Sign) :
    MirrorCube.mirror (rightBraid b sign) = rightBraid (MirrorCube.mirror b) sign.flip := by
  cases b
  simp [MirrorCube.mirror, rightBraid, MirrorCube.mirrorWord, rightWord,
    List.map_append, List.map_map, Function.comp_def, Crossing.widen] <;> rfl

/-- Right stabilization of either sign preserves the canonical filtration. -/
theorem canonical_stabilization (b : Braid) (knot : IsKnot b) (sign : Sign) (q : Int) :
    canonicalClassAbove (rightBraid b sign) q ↔ canonicalClassAbove b q := by
  cases sign with
  | positive => exact canonical_positive_stabilization b knot q
  | negative =>
    have rightKnot := (rightBraid_knot b .negative).mpr knot
    obtain ⟨old,level,mirrorLevel⟩ := MirrorCube.canonical_mirror_filtration b knot
    obtain ⟨new,level',mirrorLevel'⟩ := MirrorCube.canonical_mirror_filtration (rightBraid b .negative) rightKnot
    have mirrors (r : Int) : canonicalClassAbove (MirrorCube.mirror (rightBraid b .negative)) r ↔
        canonicalClassAbove (MirrorCube.mirror b) r := by
      rw [mirror_rightBraid]
      exact canonical_positive_stabilization _ ((MirrorCube.mirror_knot b).mpr knot) r
    have le : -new ≤ -old := (mirrorLevel (-new)).mp ((mirrors _).mp ((mirrorLevel' _).mpr (Int.le_refl _)))
    have ge : -old ≤ -new := (mirrorLevel' (-old)).mp ((mirrors _).mpr ((mirrorLevel _).mpr (Int.le_refl _)))
    have same : old = new := by omega
    rw [level' q, level q, same]

end Jones.Khovanov.StabilizationColors
