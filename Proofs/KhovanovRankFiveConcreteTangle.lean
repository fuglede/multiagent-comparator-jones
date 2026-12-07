import Proofs.KhovanovRankFiveInstanton
import Proofs.KhovanovRationalBarNatanFreeRank
import Proofs.KhovanovRationalBasepointExact
import Proofs.KhovanovRationalHomologyDimension

/-! The rank-five instanton and tangle deductions for the concrete
rational braid complexes. The geometric inputs are explicit. -/

namespace Jones.Khovanov.RationalBarNatan

variable {n : Nat} {word : BraidWord n}

namespace CyclicHomologyComparison

variable {m : Nat} {powers : Fin m → Nat}

/-- Lift from the cyclic coefficient model to the concrete polynomial classes. -/
noncomputable def write (comparison : CyclicHomologyComparison word powers) (u : TangleModule.Element powers) :
    PolynomialHomology word := Classical.choose (comparison.surjective u)

@[simp] theorem read_write (comparison : CyclicHomologyComparison word powers) (u : TangleModule.Element powers) :
    comparison.read (comparison.write u) = u := Classical.choose_spec (comparison.surjective u)

@[simp] theorem write_read (comparison : CyclicHomologyComparison word powers) (u : PolynomialHomology word) :
    comparison.write (comparison.read u) = u := comparison.injective (comparison.read_write _)

theorem write_subScaled (comparison : CyclicHomologyComparison word powers) (u v : TangleModule.Element powers) (a : Rat) :
    comparison.write (TangleModule.subScaled u a v) =
      (polynomialComplex word).combineClasses (comparison.write u) a (comparison.write v) := by
  apply comparison.injective
  simp only [comparison.read_write, comparison.read_combine]

end CyclicHomologyComparison

/-- The two linear maps on polynomial homology supplied by a proper
rational tangle replacement, with their two H-factorizations. -/
structure TangleReplacementMaps (source target : Braid) where
  forward : PolynomialHomology source.word → PolynomialHomology target.word
  backward : PolynomialHomology target.word → PolynomialHomology source.word
  forward_combine : ∀ u a v, forward ((polynomialComplex source.word).combineClasses u a v) =
    (polynomialComplex target.word).combineClasses (forward u) a (forward v)
  backward_combine : ∀ u a v, backward ((polynomialComplex target.word).combineClasses u a v) =
    (polynomialComplex source.word).combineClasses (backward u) a (backward v)
  source_factor : ∀ u, backward (forward u) = (multiplicationH source.word).homology u
  target_factor : ∀ v, forward (backward v) = (multiplicationH target.word).homology v

namespace TangleReplacementMaps

variable {source target : Braid} {m k : Nat} {powers : Fin m → Nat} {exponents : Fin k → Nat}

private noncomputable def transport {a b : Braid}
    (sourceComparison : CyclicHomologyComparison a.word powers) (into : CyclicHomologyComparison b.word exponents)
    (f : PolynomialHomology a.word → PolynomialHomology b.word)
    (linear : ∀ u c v, f ((polynomialComplex a.word).combineClasses u c v) =
      (polynomialComplex b.word).combineClasses (f u) c (f v)) :
    TangleModule.LinearMap powers exponents where
  apply x := into.read (f (sourceComparison.write x))
  map_subScaled u c v := by
    rw [sourceComparison.write_subScaled, linear, into.read_combine]

/-- Transport the geometric maps to the checked cyclic models and apply
their rank-five factorization obstruction. -/
theorem rank_ge_five (maps : TangleReplacementMaps source target)
    (sourceComparison : CyclicHomologyComparison source.word powers) (into : CyclicHomologyComparison target.word exponents)
    (positive : ∀ i, 0 < powers i) (targetPositive : ∀ i, 0 < exponents i)
    (sourceRank : (reducedComplex source.word).HasRank 5) (noFirstOrder : (List.ofFn powers).count 1 = 0)
    {r : Nat} (targetRank : (reducedComplex target.word).HasRank r) : 5 ≤ r := by
  let f := transport sourceComparison into maps.forward maps.forward_combine
  let g := transport into sourceComparison maps.backward maps.backward_combine
  have sourceFactor (u : TangleModule.Element powers) : g (f u) = TangleModule.mulH u := by
    change sourceComparison.read (maps.backward (into.write (into.read (maps.forward (sourceComparison.write u))))) = _
    rw [into.write_read, maps.source_factor, sourceComparison.read_mulH, sourceComparison.read_write]
  have targetFactor (v : TangleModule.Element exponents) : f (g v) = TangleModule.mulH v := by
    change into.read (maps.forward (sourceComparison.write (sourceComparison.read (maps.backward (into.write v))))) = _
    rw [sourceComparison.write_read, maps.target_factor, into.read_mulH, into.read_write]
  exact TangleModule.replacement_rank_ge_five_of_factorization f g sourceFactor targetFactor
    (RationalHomology.Complex.rank_eq (sourceComparison.reducedCoordinates_of_positive positive) sourceRank)
    positive noFirstOrder r
    (RationalHomology.Complex.rank_eq targetRank (into.reducedCoordinates_of_positive targetPositive))

end TangleReplacementMaps

end Jones.Khovanov.RationalBarNatan

namespace Jones.Khovanov.SmallRank

open RationalBarNatan
open RationalHomology (Complex)

private theorem nextToTop_rank_bound (basis : BigradedBasis) (genus : Nat) (rank : basis.length = 5)
    (large : 2 ≤ genus)
    (profile : ∀ q : Int, quantumRank basis q =
      if q = 0 then 1 else if q = (genus : Int) ∨ q = -(genus : Int) then 2 else 0)
    (unreducedRank : Nat)
    (nextToTopNonvanishing : unreducedRank ≤ basis.length + 2 * quantumRank basis genus →
      0 < quantumRank basis ((genus : Int) - 1)) : 10 ≤ unreducedRank := by
  have atTop : quantumRank basis genus = 2 := by rw [profile]; simp [show genus ≠ 0 by omega]
  have nextToTop : quantumRank basis ((genus : Int) - 1) = 0 := by
    rw [profile]
    have aboveZero : (genus : Int) - 1 ≠ 0 := by omega
    have belowTop : (genus : Int) - 1 ≠ (genus : Int) := by omega
    have aboveBottom : (genus : Int) - 1 ≠ -(genus : Int) := by omega
    simp [aboveZero, belowTop, aboveBottom]
  apply Classical.byContradiction
  intro tooSmall
  have nonzero := nextToTopNonvanishing (by omega)
  omega

/-- The concrete rank bounds force instanton collapse, vanishing of the
basepoint connecting map, and two torsion summands of exponent at least two. -/
theorem concrete_rank_five_collapse (b : Braid) (knot : IsKnot b)
    (reducedRank : (reducedComplex b.word).HasRank 5)
    (unreducedKh unreducedInst : Nat) (unreducedRank : (unreducedComplex b.word).HasRank unreducedKh)
    (instantonLower : 10 ≤ unreducedInst) (pageDifferentials : List Nat)
    (instantonBalance : unreducedKh = unreducedInst + 2 * pageDifferentials.sum) :
    unreducedInst = 10 ∧ unreducedKh = 10 ∧
    (∀ r ∈ pageDifferentials, r = 0) ∧
    (∀ h : ReducedHomology b.word, (basepointExact b.word).connecting h = (reducedComplex b.word).zeroClass) ∧
    ∃ (powers : Fin 2 → Nat), (∀ i, 2 ≤ powers i) ∧ (List.ofFn powers).count 1 = 0 ∧
      Nonempty (CyclicHomologyComparison b.word powers) := by
  obtain ⟨m,powers,positive,⟨comparison⟩⟩ := exists_cyclicHomologyComparison_of_knot b knot
  have reducedEq := Complex.rank_eq (comparison.reducedCoordinates_of_positive positive) reducedRank
  have unreducedEq := Complex.rank_eq unreducedRank comparison.unreducedCoordinates
  have balance := TangleModule.coneRank_two_balance positive
  rw [← unreducedEq, TangleModule.coneRank_one positive, reducedEq] at balance
  have unreducedTen : unreducedKh = 10 := by omega
  have instantonTen : unreducedInst = 10 := by omega
  have noFirstOrder : (List.ofFn powers).count 1 = 0 := by omega
  have sumZero : pageDifferentials.sum = 0 := by omega
  have notOne (i : Fin m) : powers i ≠ 1 := by
    intro eq
    exact (List.count_eq_zero.mp noFirstOrder) (List.mem_ofFn.mpr ⟨i,eq⟩)
  have firstZero := comparison.reducedCorrection_vanishes_iff.mpr notOne
  have basepointZero (h : ReducedHomology b.word) :
      (basepointExact b.word).connecting h = (reducedComplex b.word).zeroClass := by
    rw [basepoint_connecting_eq, firstZero h, Complex.combineClasses_zero]
  have two : m = 2 := by omega
  subst m
  exact ⟨instantonTen, unreducedTen, List.sum_eq_zero_iff_forall_eq_nat.mp sumZero, basepointZero,
    powers, fun i => by have := positive i; have := notOne i; omega, noFirstOrder, ⟨comparison⟩⟩

/-- With the rank-five Alexander and instanton inputs, a proper rational
tangle replacement satisfying the two factorizations cannot lower the
concrete reduced rational rank below five. -/
theorem concrete_rank_five_obstruction (b : Braid) (knot : IsKnot b) (reducedRank : (reducedComplex b.word).HasRank 5)
    (basis : BigradedBasis) (genus : Nat)
    (alexanderRank : basis.length = 5) (genusPositive : 0 < genus)
    (topNonempty : 0 < quantumRank basis genus)
    (symmetry : quantumRank basis (-(genus : Int)) = quantumRank basis genus)
    (alexanderUnit : rankEulerCoefficient basis = oneCoefficient)
    (genusOneClassification : genus = 1 → quantumRank basis 1 = 2 →
      rankEulerCoefficient basis 1 = 2 ∨ rankEulerCoefficient basis 1 = -2)
    (unreducedInst : Nat)
    (nextToTopNonvanishing : unreducedInst ≤ basis.length + 2 * quantumRank basis genus →
      0 < quantumRank basis ((genus : Int) - 1))
    (pageDifferentials : List Nat)
    (instantonBalance : ∀ r, (unreducedComplex b.word).HasRank r → r = unreducedInst + 2 * pageDifferentials.sum) :
    2 ≤ genus ∧ (∀ q : Int, quantumRank basis q =
      if q = 0 then 1 else if q = (genus : Int) ∨ q = -(genus : Int) then 2 else 0) ∧
    unreducedInst = 10 ∧ (unreducedComplex b.word).HasRank 10 ∧
    (∀ r ∈ pageDifferentials, r = 0) ∧
    (∀ h : ReducedHomology b.word, (basepointExact b.word).connecting h = (reducedComplex b.word).zeroClass) ∧
    ∀ (target : Braid), IsKnot target → TangleReplacementMaps b target →
      ∀ r, (reducedComplex target.word).HasRank r → 5 ≤ r := by
  obtain ⟨large, profile⟩ := rank_five_alexander_profile basis genus alexanderRank genusPositive topNonempty symmetry
    alexanderUnit genusOneClassification
  have atLeast := nextToTop_rank_bound basis genus alexanderRank large profile unreducedInst nextToTopNonvanishing
  obtain ⟨_, exponents, _, ⟨model⟩⟩ := exists_cyclicHomologyComparison_of_knot b knot
  let unreducedKh := TangleModule.coneRank exponents 2
  have unreducedRank : (unreducedComplex b.word).HasRank unreducedKh := model.unreducedCoordinates
  obtain ⟨instTen, khTen, collapse, connecting, powers, enough, noFirstOrder, ⟨comparison⟩⟩ :=
    concrete_rank_five_collapse b knot reducedRank unreducedKh unreducedInst unreducedRank atLeast pageDifferentials
      (instantonBalance unreducedKh unreducedRank)
  refine ⟨large,profile,instTen, khTen ▸ unreducedRank,collapse,connecting, ?_⟩
  intro target targetKnot maps r targetRank
  obtain ⟨_,_,positive,⟨targetComparison⟩⟩ := exists_cyclicHomologyComparison_of_knot target targetKnot
  exact maps.rank_ge_five comparison targetComparison (fun i => Nat.lt_of_lt_of_le (by decide) (enough i))
    positive reducedRank noFirstOrder targetRank

end Jones.Khovanov.SmallRank
