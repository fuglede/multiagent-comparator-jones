import Proofs.KhovanovUnreducedCube
import Proofs.KhovanovFirstBarNatanDifferential

/-! The quantum-raising correction on unreduced enhancements and its
compatibility with the marked-X inclusion. -/

namespace Jones.Khovanov.UnreducedCube

open ComponentGraph CutPermutation ResolutionComponents ConcreteCube SaddleEnumeration
open BraidSaddleConnectivity BarNatanConcreteSaddles BarNatanLocalAlgebra
open BraidCubeDifferential (leftSource rightSource)
open Pivot Linearization

variable {n : Nat} {word : BraidWord n}

/-- The unreduced Bar–Natan correction coefficient over F₂. -/
def correctionCoefficient (i : Fin word.length) (s t : State word) : Bool :=
  !s.1.bits i && ((List.finRange word.length).all fun j => t.1.bits j == raise s.1.bits i j) &&
    allowedWith correctionRule (rows word s.1.bits) (leftSource word i) (rightSource word i) (color s) (color t)

theorem correctionCoefficient_iff (i : Fin word.length) (s t : State word) :
    correctionCoefficient i s t = true ↔ s.1.bits i = false ∧ t.1.bits = raise s.1.bits i ∧
      allowedWith correctionRule (rows word s.1.bits) (leftSource word i) (rightSource word i)
        (color s) (color t) = true := by
  simp [correctionCoefficient, List.all_eq_true, funext_iff, and_assoc]

/-- A nonzero correction has the same coloring before and after the
saddle, so it leaves the marked label unchanged. -/
theorem correctionCoefficient_color (i : Fin word.length) {s t : State word}
    (nonzero : correctionCoefficient i s t = true) : color s = color t := by
  obtain ⟨enabled, bits, allowed⟩ := (correctionCoefficient_iff i s t).mp nonzero
  let r := orientedRows word s.1.bits
  let row := atCrossing word s.1.bits i
  let next := r.set i.val (row.1, !row.2)
  let u := leftSource word i
  let v := rightSource word i
  let isSplit := sameCircle (rows word s.1.bits) u v
  have targetRows : orientedRows word t.1.bits = next := by
    rw [bits]
    exact BraidCubeDifferential.rows_raise word s.1.bits i enabled
  have targetColor : Coloring (graph next) (color t) := by
    rw [← targetRows]
    exact colored t
  have splitTest : isSplit = true ↔ Connected (graph r) u v :=
    sameCircle_iff_connected _ (leftSource_mem word s.1.bits i)
  obtain ⟨outside, term⟩ := (allowedWith_iff correctionRule _ (leftSource_mem word s.1.bits i)
    (rightSource_mem word s.1.bits i) (fun x hx =>
      (padded s x (by simpa [rows] using hx)).trans (padded t x (by simpa [rows] using hx)).symm)).mp allowed
  change correctionRule isSplit (color s u) (color s v) (color t u) (color t v) = true at term
  apply (BarNatanGeometricSaddles.diagonal_iff r (rowAt_spec word s.1.bits i) (colored s) targetColor).mp
  refine ⟨outside, ?_, ?_, ?_⟩
  · cases h : isSplit
    · simp [correctionRule, h, mergeCorrection] at term
      exact term.1.1.trans term.1.2.symm
    · exact colored s (splitTest.mp h)
  · cases h : isSplit
    · simp [correctionRule, h, mergeCorrection] at term
      exact term.1.1.trans term.2.symm
    · simp [correctionRule, h, splitCorrection] at term
      exact term.1.1.trans term.1.2.symm
  · cases h : isSplit
    · have join : Connected (graph next) u v :=
        (BarNatanGeometricSaddles.connected_sources_after_switch r (rowAt_spec word s.1.bits i)).mpr
          (fun path => Bool.false_ne_true (h.symm.trans (splitTest.mpr path)))
      simp [correctionRule, h, mergeCorrection] at term
      exact term.1.1.trans (term.2.symm.trans (targetColor join))
    · simp [correctionRule, h, splitCorrection] at term
      exact term.1.1.trans term.2.symm

theorem marked_correctionCoefficient (i : Fin word.length) (s : ConcreteCube.State word) (t : State word) :
    correctionCoefficient i (s, true) t = (t.2 && edgeCoefficient correctionRule i s t.1) := by
  obtain ⟨reducedTarget, label⟩ := t
  cases label with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro nonzero
    have same := congrFun (correctionCoefficient_color i nonzero) ChainBasis.mark
    exact Bool.false_ne_true ((color_mark (reducedTarget, false)).symm.trans
      (same.symm.trans (color_mark (s, true))))
  | true =>
    simp only [Bool.true_and, correctionCoefficient, edgeCoefficient, localCoefficient, color_marked]

/-- Apply the unreduced correction using the same concrete edge rule. -/
def correction (v : Vector (State word)) : Vector (State word) :=
  fun t => sum (states word) fun s => sum (List.finRange word.length) fun i => v s && correctionCoefficient i s t

theorem correction_add (u v : Vector (State word)) :
    correction (add u v) = add (correction u) (correction v) := by
  funext t
  simp only [correction, add, Bool.and_xor_distrib_right, sum_xor]

theorem include_correction (v : Vector (ConcreteCube.State word)) :
    correction (includeVector v) = includeVector (BarNatanConjugation.correction v) := by
  funext t
  change sum ((ConcreteCube.states word).flatMap fun s => [(s, false), (s, true)])
      (fun s => sum (List.finRange word.length) fun i => includeVector v s && correctionCoefficient i s t) =
    (t.2 && sum (ConcreteCube.states word) fun s =>
      sum (List.finRange word.length) fun i => v s && edgeCoefficient correctionRule i s t.1)
  simp only [sum_flatMap, sum_cons, sum_nil, Bool.xor_false, includeVector, Bool.false_and,
    Bool.true_and, sum_false, Bool.false_xor, ← sum_and_left]
  apply sum_congr
  intro r _
  apply sum_congr
  intro i _
  rw [marked_correctionCoefficient]
  cases t.2 <;> cases v r <;> rfl

end Jones.Khovanov.UnreducedCube
