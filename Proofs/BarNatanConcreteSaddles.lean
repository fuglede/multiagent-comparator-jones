import Proofs.BarNatanGeometricSaddles

/-!
# Bar–Natan coefficients on the concrete braid cube

Evaluate the deformed local rule on the actual reduced states. In the
ordinary basis, its extra terms have bidegree `(1, 2)`. In the idempotent
basis, it takes precisely the edges of the fixed-color subcubes.
-/

namespace Jones.Khovanov.BarNatanConcreteSaddles

open SmoothingOrientation ResolutionComponents ComponentGraph CutPermutation
open BraidSaddleConnectivity SaddleEnumeration ConcreteCube BarNatanLocalAlgebra
open BarNatanColoring BarNatan BarNatanGeometricSaddles
open FourTailFaces (saddleRule)
open BraidCubeDifferential (leftSource rightSource)

variable {n : Nat} {word : BraidWord n}

def correctionRule (isSplit xa xb ya yb : Bool) : Bool :=
  if isSplit then splitCorrection xa ya yb else mergeCorrection xa xb ya

def deformedRule (isSplit xa xb ya yb : Bool) : Bool :=
  if isSplit then split xa ya yb else merge xa xb ya

def idempotentRule (_ xa xb ya yb : Bool) : Bool :=
  (xa == xb) && (xa == ya) && (xa == yb)

def splitAt (i : Fin word.length) (s : State word) : Bool :=
  sameCircle (rows word s.bits) (leftSource word i) (rightSource word i)

/-- Coefficient at the two resolutions of one edge, using the supplied
local rule. The edge direction is supplied separately. -/
def localCoefficient (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (i : Fin word.length) (s t : State word) : Bool :=
  allowedWith rule (rows word s.bits) (leftSource word i) (rightSource word i) s.color t.color

theorem deformedRule_expansion (isSplit xa xb ya yb : Bool) :
    deformedRule isSplit xa xb ya yb =
      (saddleRule isSplit xa xb ya yb ^^ correctionRule isSplit xa xb ya yb) := by
  cases isSplit with
  | false => exact merge_expansion xa xb ya
  | true => exact split_expansion xa ya yb

/-- In the ordinary circle basis, the deformed edge is the ordinary
edge plus its quantum-raising correction. -/
theorem deformed_expansion (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    localCoefficient deformedRule i s t =
      ((edge i s).contains t ^^ localCoefficient correctionRule i s t) := by
  have ordinary : (edge i s).contains t = localCoefficient saddleRule i s t := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, mem_edge_iff]
    simp [enabled, raised, localCoefficient, allowed, leftSource, rightSource, atCrossing]
  rw [ordinary]
  simp only [localCoefficient, allowedWith, deformedRule_expansion, Bool.and_xor_distrib_right]

private theorem localCoefficient_iff (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (i : Fin word.length) (s t : State word) :
    localCoefficient rule i s t = true ↔
      (∀ x, BraidFaceQuotient.outsideSaddle (graph (orientedRows word s.bits))
        (leftSource word i) (rightSource word i) x → s.color x = t.color x) ∧
      rule (splitAt i s) (s.color (leftSource word i)) (s.color (rightSource word i))
        (t.color (leftSource word i)) (t.color (rightSource word i)) = true := by
  exact allowedWith_iff rule _ (leftSource_mem word s.bits i) (rightSource_mem word s.bits i)
    (fun x hx => (s.padding x (by simpa [rows] using hx)).trans
      (t.padding x (by simpa [rows] using hx)).symm)

private theorem orientedRows_raised (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    orientedRows word t.bits = (orientedRows word s.bits).set i.val
      ((atCrossing word s.bits i).1, !(atCrossing word s.bits i).2) := by
  rw [raised]
  exact BraidCubeDifferential.rows_raise word s.bits i enabled

private theorem diagonal_iff_color (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    localCoefficient idempotentRule i s t = true ↔ s.color = t.color := by
  have nextColor : Coloring (graph ((orientedRows word s.bits).set i.val
      ((atCrossing word s.bits i).1, !(atCrossing word s.bits i).2))) t.color := by
    rw [← orientedRows_raised i s t enabled raised]
    exact t.colored
  rw [localCoefficient_iff]
  simp only [idempotentRule, Bool.and_eq_true, beq_iff_eq, and_assoc]
  exact BarNatanGeometricSaddles.diagonal_iff _ (rowAt_spec word s.bits i) s.colored nextColor

/-- The diagonal coefficient agrees with the free coordinate update
used in the contracting homotopy. -/
theorem idempotent_iff (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    localCoefficient idempotentRule i s t = true ↔
      free word s.color i = true ∧ t = setState s i true := by
  rw [diagonal_iff_color i s t enabled raised]
  constructor
  · intro colors
    have sourceAccepts := ((coloring_iff_rows word s.bits s.color).mp s.colored).2 i
    have targetAccepts := ((coloring_iff_rows word t.bits t.color).mp t.colored).2 i
    rw [enabled] at sourceAccepts
    rw [raised, raise_same, ← colors] at targetAccepts
    have hf : free word s.color i = true := Bool.and_eq_true_iff.mpr ⟨sourceAccepts, targetAccepts⟩
    refine ⟨hf, State.ext_by_bits_color ?_ ((setState_color s i true).trans colors).symm⟩
    funext j
    by_cases hj : j = i
    · subst j
      rw [raised, raise_same, setState_bits_at s i true hf]
    · rw [raised, raise_other _ hj, setState_bits_other s true hj]
  · rintro ⟨_, rfl⟩
    exact (setState_color s i true).symm

private theorem splitAt_iff (i : Fin word.length) (s : State word) :
    splitAt i s = true ↔ Connected (graph (orientedRows word s.bits))
      (leftSource word i) (rightSource word i) :=
  sameCircle_iff_connected _ (leftSource_mem word s.bits i)

/-- The correction is a monochromatic merge on X or a monochromatic
split on 1, with all other colors carried over. -/
theorem correction_iff (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    localCoefficient correctionRule i s t = true ↔
      s.color = t.color ∧ s.color (leftSource word i) = !splitAt i s := by
  have sourceEq : splitAt i s = true → s.color (leftSource word i) = s.color (rightSource word i) :=
    fun hs => s.colored ((splitAt_iff i s).mp hs)
  have targetEq : splitAt i s = false → t.color (leftSource word i) = t.color (rightSource word i) := by
    intro hs
    have h := (connected_sources_after_switch _ (rowAt_spec word s.bits i)).mpr
      (fun he => Bool.false_ne_true (hs.symm.trans ((splitAt_iff i s).mpr he)))
    have h' : Connected (graph (orientedRows word t.bits)) (leftSource word i) (rightSource word i) := by
      rw [orientedRows_raised i s t enabled raised]
      exact h
    exact t.colored h'
  have diag := (localCoefficient_iff idempotentRule i s t).symm.trans
    (diagonal_iff_color i s t enabled raised)
  simp only [idempotentRule, Bool.and_eq_true, beq_iff_eq, and_assoc] at diag
  rw [localCoefficient_iff, ← diag]
  cases h : splitAt i s with
  | false =>
    have ht := targetEq h
    simp only [correctionRule, Bool.false_eq_true, ite_false, splitCorrection,
      mergeCorrection, Bool.and_eq_true, Bool.not_false]
    grind
  | true =>
    have hs := sourceEq h
    simp only [correctionRule, ite_true, splitCorrection, Bool.and_eq_true, Bool.not_true]
    grind

/-- The correction raises the actual reduced normalization by `(1, 2)`. -/
theorem correction_bidegree (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i)
    (nonzero : localCoefficient correctionRule i s t = true) :
    t.bidegree = (s.bidegree.1 + 1, s.bidegree.2 + 2) := by
  obtain ⟨colors, localColor⟩ := (correction_iff i s t enabled raised).mp nonzero
  have height : t.height = s.height + 1 := by
    change codeHeight t.bits = codeHeight s.bits + 1
    rw [raised, codeHeight_raise _ _ enabled]
  have next := orientedRows_raised i s t enabled raised
  have targetColored : Coloring (graph ((orientedRows word s.bits).set i.val
      ((atCrossing word s.bits i).1, !(atCrossing word s.bits i).2))) s.color := by
    rw [← next, colors]
    exact t.colored
  have balance := sameColor_weight _ (rowAt_spec word s.bits i) s.colored targetColored
  have weight : circleWeight (orientedRows word t.bits) t.color =
      circleWeight (orientedRows word s.bits) s.color + 1 := by
    rw [← colors, next]
    change circleWeight _ s.color = circleWeight _ s.color + 1
    cases h : splitAt i s with
    | false =>
      have no : ¬Connected (graph (orientedRows word s.bits))
          (leftSource word i) (rightSource word i) := by
        intro he
        exact Bool.false_ne_true (h.symm.trans ((splitAt_iff i s).mpr he))
      have gain := balance.2 no
      change circleWeight _ s.color = circleWeight _ s.color -
        ResolutionLabelDegree.labelWeight (s.color (leftSource word i)) at gain
      simpa [h, localColor, ResolutionLabelDegree.labelWeight, atCrossing] using gain
    | true =>
      have gain := balance.1 ((splitAt_iff i s).mp h)
      change circleWeight _ s.color = circleWeight _ s.color +
        ResolutionLabelDegree.labelWeight (s.color (leftSource word i)) at gain
      simpa [h, localColor, ResolutionLabelDegree.labelWeight, atCrossing] using gain
  apply Prod.ext
  · change homologicalDegree word t.height = homologicalDegree word s.height + 1
    unfold homologicalDegree
    omega
  · change quantumShift word t.height + ChainBasis.labelDegree t.labels =
      quantumShift word s.height + ChainBasis.labelDegree s.labels + 2
    rw [labelDegree_of_circleWeight, labelDegree_of_circleWeight, weight]
    unfold quantumShift homologicalDegree
    omega

end Jones.Khovanov.BarNatanConcreteSaddles
