import Proofs.JonesCrossingSkein
import Proofs.JonesValueAtOne
import Proofs.ClosurePermutation
import Proofs.ThreeStrandDetection

/-!
# The first derivative of the Jones polynomial at one

The oriented smoothing at a crossing of a knot has two components.
The skein relation then makes the first moment invariant under a
crossing change. Mirroring changes its sign, so it is zero.
-/

namespace Jones

open ClosureRowEdges ExactEvaluator SparseLaurent ResolutionThreeRoutings

private theorem componentCount_delete_vertical (u v : Rows n) (i : Fin n) :
    componentCount (u ++ (i,.vertical) :: v) = componentCount (u ++ v) := by
  induction u generalizing v with
  | nil => exact SmoothingBlockReduction.componentCount_vertical_cons i v
  | cons first tail ih =>
    calc
      componentCount ((first :: tail) ++ (i,.vertical) :: v) =
          componentCount (tail ++ (i,.vertical) :: (v ++ [first])) := by
        simpa [List.append_assoc] using
          CircularSmoothingGraph.componentCount_cons_append first (tail ++ (i,.vertical) :: v)
      _ = componentCount (tail ++ (v ++ [first])) := ih _
      _ = componentCount ((first :: tail) ++ v) := by
        simpa [List.append_assoc] using (CircularSmoothingGraph.componentCount_cons_append first (tail ++ v)).symm

/-- Deleting a crossing of a braid whose closure is a knot gives a
two-component closure, the oriented smoothing in the skein relation. -/
theorem smoothing_components_of_knot (front back : BraidWord n) (i : Fin n)
    (knot : IsKnot ⟨n,front ++ ⟨i,.positive⟩ :: back⟩) :
    componentCount ((front ++ back).map fun c => (c.index,.crossed)) = 2 := by
  have crossed : componentCount (crossedRows front ++ (i,.crossed) :: crossedRows back) = 1 := by
    simpa only [IsKnot, crossedRows, List.map_append, List.map_cons] using knot
  have notOne : componentCount (crossedRows front ++ crossedRows back) ≠ 1 := by
    intro single
    have deleted : IsKnot ⟨n,front ++ back⟩ := by
      simpa only [IsKnot, crossedRows, List.map_append] using single
    have h := ClosurePermutation.word_length_parity_of_isKnot _ knot
    have h' := ClosurePermutation.word_length_parity_of_isKnot _ deleted
    simp only [List.length_append, List.length_cons] at h h'
    omega
  have counts := three_counts (crossedRows front) (crossedRows back) i
  dsimp only at counts
  rw [crossed, componentCount_delete_vertical] at counts
  have pos := componentCount_positive (crossedRows front ++ crossedRows back)
  have size : componentCount (crossedRows front ++ crossedRows back) = 2 := by omega
  simpa only [crossedRows, List.map_append] using size

private def shiftDifference (p q : Polynomial) (d k : Int) : Polynomial :=
  addShift (addShift [] p d 1) q k (-1)

private theorem coefficient_shiftDifference (p q : Polynomial) (d k e : Int) :
    coefficient (shiftDifference p q d k) e = coefficient p (e-d) - coefficient q (e-k) := by
  rw [shiftDifference, coefficient_addShift, coefficient_addShift]
  change 0 + 1 * coefficient p (e-d) + -1 * coefficient q (e-k) = _
  simp [Int.sub_eq_add_neg]

private theorem firstMoment_shiftDifference (p q : Polynomial) (d k : Int) :
    firstMoment (shiftDifference p q d k) =
      (firstMoment p + d * valueAtOne p) - (firstMoment q + k * valueAtOne q) := by
  rw [shiftDifference, firstMoment_addShift, firstMoment_addShift, firstMoment_nil]
  simp [Int.sub_eq_add_neg]

private theorem firstMoment_switch (front back : BraidWord n) (i : Fin n)
    (knot : IsKnot ⟨n,front ++ ⟨i,.positive⟩ :: back⟩) :
    firstMoment (referencePolynomial ⟨n,front ++ ⟨i,.positive⟩ :: back⟩) =
      firstMoment (referencePolynomial ⟨n,front ++ ⟨i,.negative⟩ :: back⟩) := by
  let plus : Braid := ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
  let minus : Braid := ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
  let zero : Braid := ⟨n,front ++ back⟩
  let p := referencePolynomial plus
  let q := referencePolynomial minus
  let r := referencePolynomial zero
  have minusKnot : IsKnot minus := by
    simpa only [minus, IsKnot, List.map_append, List.map_cons] using knot
  have ep : valueAtOne p = 1 := jones_value_at_one_of_knot plus knot
  have eq : valueAtOne q = 1 := jones_value_at_one_of_knot minus minusKnot
  have er : valueAtOne r = -2 := by
    rw [jones_value_at_one]
    change (-2 : Int) ^ (componentCount ((front ++ back).map fun c => (c.index,.crossed)) - 1) = -2
    rw [smoothing_components_of_knot front back i knot]
    decide
  have coefficients : coefficient (shiftDifference p q 4 (-4)) = coefficient (shiftDifference r r (-2) 2) := by
    funext e
    rw [coefficient_shiftDifference, coefficient_shiftDifference]
    simp only [p,q,r,plus,minus,zero,referencePolynomial_correct]
    rw [show e - (-4) = e+4 by omega, show e - (-2) = e+2 by omega]
    exact jonesCoefficient_skein front back i e
  have moments : firstMoment (shiftDifference p q 4 (-4)) = firstMoment (shiftDifference r r (-2) 2) :=
    weightedSum_congr coefficients id
  rw [firstMoment_shiftDifference, firstMoment_shiftDifference, ep, eq, er] at moments
  change firstMoment p = firstMoment q
  omega

private def mirror (c : Crossing n) : Crossing n := ⟨c.index,c.sign.flip⟩

private theorem firstMoment_mirror_in_context (u v : BraidWord n) (knot : IsKnot ⟨n,u ++ v⟩) :
    firstMoment (referencePolynomial ⟨n,u ++ v⟩) =
      firstMoment (referencePolynomial ⟨n,u ++ v.map mirror⟩) := by
  induction v generalizing u with
  | nil => rfl
  | cons c tail ih =>
    have step :
        firstMoment (referencePolynomial ⟨n,u ++ c :: tail⟩) =
          firstMoment (referencePolynomial ⟨n,u ++ mirror c :: tail⟩) := by
      obtain ⟨i,s⟩ := c
      cases s
      · exact firstMoment_switch u tail i knot
      · have positive : IsKnot ⟨n,u ++ ⟨i,.positive⟩ :: tail⟩ := by
          simpa only [IsKnot, List.map_append, List.map_cons] using knot
        exact (firstMoment_switch u tail i positive).symm
    have nextKnot : IsKnot ⟨n,(u ++ [mirror c]) ++ tail⟩ := by
      simpa only [IsKnot, mirror, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append] using knot
    have finish := ih (u ++ [mirror c]) nextKnot
    exact step.trans (by simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using finish)

/-- The first derivative of the Jones Laurent polynomial of a knot at
one is zero, in the challenge's variable A. -/
theorem jones_firstMoment_zero_of_knot (b : Braid) (knot : IsKnot b) :
    firstMoment (referencePolynomial b) = 0 := by
  obtain ⟨n,w⟩ := b
  have unchanged : firstMoment (referencePolynomial ⟨n,w⟩) =
      firstMoment (referencePolynomial ⟨n,w.map mirror⟩) := firstMoment_mirror_in_context [] w knot
  have reflection : coefficient (referencePolynomial ⟨n,w.map mirror⟩) =
      coefficient (reflectDegrees (referencePolynomial ⟨n,w⟩)) := by
    funext e
    rw [referencePolynomial_correct, coefficient_reflectDegrees, referencePolynomial_correct]
    exact ThreeStrand.jonesCoefficient_mirror w e
  have same : firstMoment (referencePolynomial ⟨n,w.map mirror⟩) =
      firstMoment (reflectDegrees (referencePolynomial ⟨n,w⟩)) :=
    weightedSum_congr reflection id
  rw [same, firstMoment_reflectDegrees] at unchanged
  omega

/-- A knot with monomial Jones polynomial has the unit Jones polynomial.
Its value at one fixes the coefficient and its first moment fixes the degree. -/
theorem jonesCoefficient_eq_one_of_monomial (b : Braid) (knot : IsKnot b) (d a : Int)
    (monomial : ∀ e, jonesCoefficient b e = if e = d then a else 0) :
    jonesCoefficient b = oneCoefficient := by
  let term : Polynomial := [(d,a)]
  have eq : coefficient (referencePolynomial b) = coefficient term := by
    funext e
    rw [referencePolynomial_correct]
    simpa [term, coefficient] using monomial e
  have value : valueAtOne (referencePolynomial b) = valueAtOne term :=
    weightedSum_congr eq (fun _ => 1)
  have moment : firstMoment (referencePolynomial b) = firstMoment term :=
    weightedSum_congr eq id
  rw [jones_value_at_one_of_knot b knot] at value
  rw [jones_firstMoment_zero_of_knot b knot] at moment
  have coeff : a = 1 := by simpa [term, valueAtOne, weightedSum] using value.symm
  have degree : d = 0 := by simpa [term, firstMoment, weightedSum, coeff] using moment.symm
  funext e
  simp [monomial, coeff, degree, oneCoefficient]

end Jones
