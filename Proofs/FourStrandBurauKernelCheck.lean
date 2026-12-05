import Proofs.FourStrandKernelCandidates
import Init.Data.Vector.OfFn

/-!
# Finite exact tests for the four-strand Burau kernel

Each entry of a Burau matrix for a word of length `L` is supported on
`[-L,L]` in the variable `t`. Checking the three basis columns at
`2L+1` distinct nonzero rational parameters therefore certifies the
kernel condition over the Laurent polynomials.
-/

namespace Jones.TL₄

open SparseLaurent

private abbrev PolyColumn := Fin 3 → Polynomial

private def basis (i j : Fin 3) : Rat := if j = i then 1 else 0
private def polyBasis (i j : Fin 3) : Polynomial := if j = i then [(0, 1)] else []

private def polyCrossing (c : Crossing 3) (u : PolyColumn) (j : Fin 3) : Polynomial :=
  if j = c.index then
    let left := if j.val = 0 then [] else if j.val = 1 then u 0 else u 1
    let right := if j.val = 2 then [] else if j.val = 1 then u 2 else u 1
    match c.sign with
    | .positive => addShift (addShift right left 1 1) (u j) 1 (-1)
    | .negative => addShift (addShift left right (-1) 1) (u j) (-1) (-1)
  else u j

private def polyWord : BraidWord 3 → PolyColumn → PolyColumn
  | [], u => u
  | c :: w, u => polyCrossing c (polyWord w u)

private theorem evaluate_polyCrossing (t : Rat) (ht : t ≠ 0) (c : Crossing 3) (u : PolyColumn) (j : Fin 3) :
    evaluate t (polyCrossing c u j) = burauGenerator t t⁻¹ c (fun k => evaluate t (u k)) j := by
  obtain ⟨index, sign⟩ := c
  by_cases same : j = index
  · subst index
    rcases fin_three j with rfl | rfl | rfl <;> cases sign <;>
      simp [polyCrossing, burauGenerator, evaluate_addShift _ ht, show evaluate t [] = 0 from rfl,
        Rat.intCast_neg, Rat.one_mul, Lean.Grind.Field.zpow_neg_one] <;> grind
  · simp [polyCrossing, burauGenerator, same]

private theorem evaluate_polyWord (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) (u : PolyColumn) :
    (fun j => evaluate t (polyWord w u j)) = burauWord t t⁻¹ w (fun j => evaluate t (u j)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    funext j
    rw [polyWord, evaluate_polyCrossing t ht, ih, burauWord]

private theorem evaluate_polyBasis (t : Rat) (i : Fin 3) :
    (fun j => evaluate t (polyBasis i j)) = basis i := by
  funext j
  by_cases h : j = i <;> simp [polyBasis, basis, h, evaluate, Rat.add_zero, Rat.mul_one]

private theorem supportedIn_nil (lo hi : Int) : SupportedIn [] lo hi := fun _ _ => rfl

private theorem supportedIn_widen (p : Polynomial) (lo hi lo' hi' : Int)
    (support : SupportedIn p lo hi) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    SupportedIn p lo' hi' :=
  fun e h => support e (by omega)

private theorem supportedIn_addShift (p q : Polynomial) (lo hi lq hq d a : Int)
    (hp : SupportedIn p lo hi) (hq' : SupportedIn q lq hq)
    (hl : lo ≤ lq + d) (hh : hq + d ≤ hi) :
    SupportedIn (addShift p q d a) lo hi := by
  intro e outside
  rw [coefficient_addShift, hp e outside, hq' (e - d) (by omega)]
  simp

private theorem supportedIn_polyBasis (i j : Fin 3) : SupportedIn (polyBasis i j) 0 0 := by
  intro e h
  have ne : e ≠ 0 := by omega
  by_cases eq : j = i <;> simp [polyBasis, eq, coefficient, ne]

private theorem supportedIn_polyCrossing (c : Crossing 3) (u : PolyColumn) (lo hi : Int)
    (support : ∀ j, SupportedIn (u j) lo hi) (j : Fin 3) :
    SupportedIn (polyCrossing c u j) (lo - 1) (hi + 1) := by
  let left := if j.val = 0 then [] else if j.val = 1 then u 0 else u 1
  let right := if j.val = 2 then [] else if j.val = 1 then u 2 else u 1
  have hl : SupportedIn left lo hi := by
    unfold left
    split
    · exact supportedIn_nil lo hi
    · split <;> exact support _
  have hr : SupportedIn right lo hi := by
    unfold right
    split
    · exact supportedIn_nil lo hi
    · split <;> exact support _
  have widen (p : Polynomial) (h : SupportedIn p lo hi) :
      SupportedIn p (lo - 1) (hi + 1) := supportedIn_widen p lo hi _ _ h (by omega) (by omega)
  change SupportedIn (if j = c.index then
      match c.sign with
      | .positive => addShift (addShift right left 1 1) (u j) 1 (-1)
      | .negative => addShift (addShift left right (-1) 1) (u j) (-1) (-1)
    else u j) (lo - 1) (hi + 1)
  split
  · cases c.sign
    · exact supportedIn_addShift _ _ _ _ lo hi 1 (-1)
        (supportedIn_addShift _ _ _ _ lo hi 1 1 (widen right hr) hl (by omega) (by omega))
        (support j) (by omega) (by omega)
    · exact supportedIn_addShift _ _ _ _ lo hi (-1) (-1)
        (supportedIn_addShift _ _ _ _ lo hi (-1) 1 (widen left hl) hr (by omega) (by omega))
        (support j) (by omega) (by omega)
  · exact widen _ (support j)

private theorem supportedIn_polyWord (w : BraidWord 3) (i j : Fin 3) :
    SupportedIn (polyWord w (polyBasis i) j) (-(w.length : Int)) (w.length : Int) := by
  induction w generalizing j with
  | nil => exact supportedIn_polyBasis i j
  | cons c w ih =>
    have step := supportedIn_polyCrossing c (polyWord w (polyBasis i)) (-(w.length : Int)) w.length ih j
    change SupportedIn (polyCrossing c (polyWord w (polyBasis i)) j) (-((w.length + 1 : Nat) : Int))
      ((w.length + 1 : Nat) : Int)
    simpa [Int.sub_eq_add_neg, Int.neg_add, Int.add_comm] using step

private theorem burauGenerator_linear (t ti a b : Rat) (c : Crossing 3) (x y : Column3 Rat) :
    burauGenerator t ti c (fun j => a * x j + b * y j) =
      fun j => a * burauGenerator t ti c x j + b * burauGenerator t ti c y j := by
  funext j
  obtain ⟨index, sign⟩ := c
  by_cases same : j = index
  · subst index
    rcases fin_three j with rfl | rfl | rfl <;> cases sign <;>
      simp [burauGenerator] <;> grind
  · simp [burauGenerator, same]

private theorem burauWord_linear (t ti a b : Rat) (w : BraidWord 3) (x y : Column3 Rat) :
    burauWord t ti w (fun j => a * x j + b * y j) =
      fun j => a * burauWord t ti w x j + b * burauWord t ti w y j := by
  induction w with
  | nil => rfl
  | cons c w ih => simp only [burauWord, ih, burauGenerator_linear]

private theorem burauWord_identity_of_basis (t ti : Rat) (w : BraidWord 3)
    (fixed : ∀ i, burauWord t ti w (basis i) = basis i) (x : Column3 Rat) :
    burauWord t ti w x = x := by
  let rest : Column3 Rat := fun j => x 1 * basis 1 j + x 2 * basis 2 j
  let expanded : Column3 Rat := fun j => x 0 * basis 0 j + 1 * rest j
  have expansion : expanded = x := by
    funext j
    rcases fin_three j with rfl | rfl | rfl <;>
      simp [expanded, rest, basis, Rat.mul_one, Rat.mul_zero, Rat.add_zero, Rat.zero_add, Rat.one_mul]
  have restFixed : burauWord t ti w rest = rest := by
    simp [rest, burauWord_linear, fixed]
  have expandedFixed : burauWord t ti w expanded = expanded := by
    simp only [expanded, burauWord_linear, fixed, restFixed]
  rw [← expansion]
  exact expandedFixed

private def vectorWord (t ti : Rat) : BraidWord 3 → Vector Rat 3 → Vector Rat 3
  | [], u => u
  | c :: w, u =>
    let tail := vectorWord t ti w u
    Vector.ofFn (burauGenerator t ti c tail.get)

private theorem get_ofFn (f : Column3 Rat) : (Vector.ofFn f).get = f := by
  funext j
  simp [Vector.get]
  congr 1

private theorem vectorWord_correct (t ti : Rat) (w : BraidWord 3) (u : Vector Rat 3) :
    (vectorWord t ti w u).get = burauWord t ti w u.get := by
  induction w with
  | nil => rfl
  | cons c w ih => simp only [vectorWord, get_ofFn, ih, burauWord]

/-- Evaluate one Burau matrix column, storing all three entries after each
crossing so later entries can reuse them. -/
def burauColumnAt (t : Rat) (w : BraidWord 3) (i : Fin 3) : Vector Rat 3 :=
  vectorWord t t⁻¹ w (Vector.ofFn (basis i))

theorem burauColumnAt_correct (t : Rat) (w : BraidWord 3) (i : Fin 3) :
    (burauColumnAt t w i).get = burauWord t t⁻¹ w (basis i) := by
  simp only [burauColumnAt, vectorWord_correct, get_ofFn]

/-- Check the matrix of the braid on the three basis columns at
`2 * w.length + 1` distinct positive rational parameters. -/
def checkBurauKernel (w : BraidWord 3) : Bool :=
  (integerSamples (2 * w.length + 1)).all fun t =>
    (List.finRange 3).all fun i =>
      let column := burauColumnAt t w i
      (List.finRange 3).all fun j => decide (column.get j = basis i j)

theorem checkBurauKernel_eq_true_iff (w : BraidWord 3) :
    checkBurauKernel w = true ↔ ∀ (t : Rat), t ≠ 0 → ∀ x, burauWord t t⁻¹ w x = x := by
  let samples := integerSamples (2 * w.length + 1)
  have nonzero := integerSamples_nonzero (2 * w.length + 1)
  have conditions : checkBurauKernel w = true ↔
      ∀ t ∈ samples, ∀ i j, burauWord t t⁻¹ w (basis i) j = basis i j := by
    simp [checkBurauKernel, samples, List.all_eq_true, decide_eq_true_eq, burauColumnAt_correct]
  rw [conditions]
  constructor
  · intro test t ht x
    apply burauWord_identity_of_basis
    intro i
    funext j
    have coeff :
        coefficient (polyWord w (polyBasis i) j) = coefficient (polyBasis i j) := by
      apply coefficient_eq_of_samples _ _ (-(w.length : Int)) (w.length : Int) samples
        (integerSamples_nodup _) nonzero (by simp [samples]; omega)
        (supportedIn_polyWord w i j)
        (supportedIn_widen _ 0 0 _ _ (supportedIn_polyBasis i j) (by omega) (by omega))
      intro a ha
      rw [show evaluate a (polyWord w (polyBasis i) j) = burauWord a a⁻¹ w (basis i) j by
        simpa only [evaluate_polyBasis] using congrFun (evaluate_polyWord a (nonzero a ha) w (polyBasis i)) j]
      rw [show evaluate a (polyBasis i j) = basis i j from congrFun (evaluate_polyBasis a i) j]
      exact test a ha i j
    have eval := evaluate_congr t (congrFun coeff)
    rw [← congrFun (evaluate_polyBasis t i)]
    simpa only [evaluate_polyBasis] using (congrFun (evaluate_polyWord t ht w (polyBasis i)) j).symm.trans eval
  · intro fixed t ht i j
    exact congrFun (fixed t (nonzero t ht) (basis i)) j

/-- A successful finite check supplies the kernel hypothesis in the
counterexample criterion. -/
theorem checkBurauKernel_sound (w : BraidWord 3) (test : checkBurauKernel w = true) :
    BurauKernelAtBracketParameters w := by
  intro a ha x
  have inv : a ^ (-4 : Int) * a ^ (4 : Int) = 1 := by
    rw [← Rat.zpow_add ha, show (-4 : Int) + 4 = 0 by decide, Rat.zpow_zero]
  have ht : a ^ (-4 : Int) ≠ 0 := by
    intro zero
    rw [zero, Rat.zero_mul] at inv
    exact (by decide : (0 : Rat) ≠ 1) inv
  have hev := (checkBurauKernel_eq_true_iff w).1 test _ ht x
  rw [← Rat.zpow_neg] at hev
  exact hev

/-- The finite check and a nontrivial insertion into any four-strand
unit-Jones knot yield a counterexample. -/
theorem counterexample_of_checked_kernelInsertion (w base : BraidWord 3)
    (test : checkBurauKernel w = true) (knot : IsKnot ⟨3, base⟩)
    (unit : jonesCoefficient ⟨3, base⟩ = oneCoefficient)
    (nontrivial : ¬ IsUnknot ⟨3, kernelInsertion w base⟩) :
    ∃ b : Braid, IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b :=
  ⟨⟨3, kernelInsertion w base⟩, (kernelInsertion_isKnot_iff w base).2 knot,
    (kernelInsertion_jones w base (checkBurauKernel_sound w test)).trans unit, nontrivial⟩

/-- An exact finite kernel check and a certificate that the candidate is
nontrivial together give a counterexample to Jones detection. -/
theorem counterexample_of_checked_kernelCandidate (w : BraidWord 3)
    (test : checkBurauKernel w = true) (nontrivial : ¬ IsUnknot ⟨3, kernelCandidate w⟩) :
    ∃ b : Braid, IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b :=
  counterexample_of_kernelCandidate w (checkBurauKernel_sound w test) nontrivial

end Jones.TL₄
