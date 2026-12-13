import Proofs.FourStrandFoxColoring
import Proofs.SparseLaurentRingEvaluation

/-!
The normalized determinant expressed by the four-strand coloring equations
can be evaluated in any commutative ring, including at a fourth root where
the geometric factor in the reduced determinant vanishes.
-/

namespace Jones.TL₄.ColorSpecialization

open SparseLaurent Lean.Grind
attribute [local instance] Ring.intCast

variable {K : Type} [CommRing K] (f : Int → K)
  (zero : f 0 = 1) (add : ∀ a b, f (a+b) = f a * f b)

private def Realizes (u : Rat → Rat) (v : K) : Prop :=
  ∃ p : Polynomial, (∀ t : Rat, t ≠ 0 → evaluate t p = u t) ∧ weightedEval f p = v

private theorem mono (k : Int) : Realizes f (fun t => t^k) (f k) := by
  refine ⟨[(k,1)], ?_, ?_⟩
  · intro t _
    simp [evaluate, Rat.add_zero]
  · simp [Ring.intCast_one, Semiring.one_mul, Semiring.add_zero]

include zero add

omit add in
private theorem one : Realizes f (fun _ => 1) 1 := by
  simpa only [Rat.zpow_zero, zero] using mono f 0

omit zero add in
private theorem nil : Realizes f (fun _ => 0) 0 :=
  ⟨[], fun _ _ => rfl, rfl⟩

private theorem plus {g h : Rat → Rat} {a b : K}
    (l : Realizes f g a) (r : Realizes f h b) : Realizes f (fun t => g t+h t) (a+b) := by
  obtain ⟨p,hp,x⟩ := l
  obtain ⟨q,hq,y⟩ := r
  refine ⟨addShift p q 0 1, fun t ht => ?_, ?_⟩
  · rw [evaluate_addShift _ ht, hp t ht, hq t ht]; simp
  · rw [weightedEval_addShift _ add, x, y, zero, Ring.intCast_one, Semiring.one_mul,
      Semiring.one_mul]

private theorem minus {g h : Rat → Rat} {a b : K}
    (l : Realizes f g a) (r : Realizes f h b) : Realizes f (fun t => g t-h t) (a-b) := by
  obtain ⟨p,hp,x⟩ := l
  obtain ⟨q,hq,y⟩ := r
  refine ⟨addShift p q 0 (-1), fun t ht => ?_, ?_⟩
  · rw [evaluate_addShift _ ht, hp t ht, hq t ht]; simp; grind
  · rw [weightedEval_addShift _ add, x, y, zero, Ring.intCast_neg, Ring.intCast_one]
    grind only

omit zero add in
private theorem product_eval (weight : Int → K) (h : ∀ a b, weight (a+b) = weight a * weight b)
    (p q acc : Polynomial) :
    weightedEval weight (q.foldl (fun r (e,c) => addShift r p e c) acc) =
      weightedEval weight acc + weightedEval weight p * weightedEval weight q := by
  induction q generalizing acc with
  | nil => simp only [List.foldl_nil, weightedEval_nil]; grind only
  | cons term tail ih =>
    obtain ⟨e,c⟩ := term
    rw [List.foldl_cons, ih, weightedEval_addShift _ h, weightedEval_cons]
    grind only

omit zero in
private theorem times {g h : Rat → Rat} {a b : K}
    (l : Realizes f g a) (r : Realizes f h b) : Realizes f (fun t => g t*h t) (a*b) := by
  obtain ⟨p,hp,x⟩ := l
  obtain ⟨q,hq,y⟩ := r
  refine ⟨q.foldl (fun r (e,c) => addShift r p e c) [], fun t ht => ?_, ?_⟩
  · have eq := product_eval (fun e => t^e) (fun a b => Rat.zpow_add ht a b) p q []
    simp only [weightedEval_eq_evaluate, hp t ht, hq t ht] at eq
    simpa [evaluate, Rat.zero_add] using eq
  · rw [product_eval f add, weightedEval_nil, x, y]; grind only

private theorem crossing (c : Crossing 3) (u : Fin 4 → Rat → Rat) (v : Fin 4 → K)
    (hu : ∀ i, Realizes f (u i) (v i)) (j : Fin 4) :
    Realizes f (fun t => linearColorCrossing t t⁻¹ c (fun i => u i t) j)
      (linearColorCrossing (f 1) (f (-1)) c v j) := by
  have t : Realizes f (fun t => t) (f 1) := by simpa using mono f 1
  have ti : Realizes f (fun t => t⁻¹) (f (-1)) := by simpa [Field.zpow_neg_one] using mono f (-1)
  unfold linearColorCrossing
  dsimp only
  by_cases left : j = c.index.castSucc
  · simp only [ite_eq_left left]
    cases c.sign
    · exact plus f zero add (times f add (minus f zero add (one f zero) t) (hu _))
        (times f add t (hu _))
    · exact hu _
  · simp only [ite_eq_right left]
    by_cases right : j = c.index.succ
    · simp only [ite_eq_left right]
      cases c.sign
      · exact hu _
      · exact plus f zero add (times f add ti (hu _))
          (times f add (minus f zero add (one f zero) ti) (hu _))
    · simpa only [ite_eq_right right] using hu j

private theorem word (w : BraidWord 3) (u : Fin 4 → Rat → Rat) (v : Fin 4 → K)
    (hu : ∀ i, Realizes f (u i) (v i)) (j : Fin 4) :
    Realizes f (fun t => linearColorWord t t⁻¹ w (fun i => u i t) j)
      (linearColorWord (f 1) (f (-1)) w v j) := by
  induction w generalizing u v with
  | nil => exact hu j
  | cons c w ih =>
    exact ih (fun i t => linearColorCrossing t t⁻¹ c (fun k => u k t) i)
      (linearColorCrossing (f 1) (f (-1)) c v) (crossing f zero add c u v hu)

omit add in
private theorem basis (i j : Fin 3) :
    Realizes f (fun _ => supported j 1 i) (supported j 1 i) := by
  by_cases h : i = j
  · simpa [supported, h] using one f zero
  · simpa [supported, h] using nil f

private theorem entry (w : BraidWord 3) (i j : Fin 3) :
    Realizes f (fun t => linearColorFixedMatrix t t⁻¹ w i j)
      (linearColorFixedMatrix (f 1) (f (-1)) w i j) := by
  have final (k : Fin 4) : Realizes f
      (fun t => linearColorWord t t⁻¹ w (colorsFromDifferences (supported j 1)) k)
      (linearColorWord (f 1) (f (-1)) w (colorsFromDifferences (supported j 1)) k) := by
    apply word f zero add w (fun i _ => colorsFromDifferences (supported j 1) i)
    intro k
    unfold colorsFromDifferences
    split
    · exact plus f zero add (plus f zero add (basis f zero 0 j) (basis f zero 1 j))
        (basis f zero 2 j)
    · split
      · exact plus f zero add (basis f zero 1 j) (basis f zero 2 j)
      · split
        · exact basis f zero 2 j
        · exact nil f
  unfold linearColorFixedMatrix
  dsimp only
  by_cases first : i = 0
  · simpa only [ite_eq_left first] using final 3
  · simp only [ite_eq_right first, colorDifferences]
    exact minus f zero add (basis f zero i j) (minus f zero add (final _) (final _))

omit zero add in
def det {R : Type} [CommRing R] (m : Fin 3 → Column3 R) :=
  m 0 0*(m 1 1*m 2 2-m 2 1*m 1 2)+m 1 0*(m 2 1*m 0 2-m 0 1*m 2 2)+
    m 2 0*(m 0 1*m 1 2-m 1 1*m 0 2)

private theorem determinant (w : BraidWord 3) :
    Realizes f (fun t => linearColorFixedDeterminant t t⁻¹ w)
      (linearColorFixedDeterminant (f 1) (f (-1)) w) := by
  change Realizes f (fun t => det (linearColorFixedMatrix t t⁻¹ w))
    (det (linearColorFixedMatrix (f 1) (f (-1)) w))
  unfold det
  repeat first | apply entry f zero add | apply plus f zero add | apply minus f zero add |
    apply times f add

/-- The determinant identity after removing the four-strand geometric factor,
including specializations where that factor itself vanishes. -/
theorem unitJones_fixed (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    linearColorFixedDeterminant (f 1) (f (-1)) w =
      f ((writhe w-3)/2) * weightedEval f (normalizedBurauLaurent ((writhe w).natAbs/2)) := by
  obtain ⟨p,hp,x⟩ := determinant f zero add w
  let k := (writhe w-3)/2
  let n := (writhe w).natAbs/2
  let q := addShift [] (normalizedBurauLaurent n) k 1
  have eq : coefficient p = coefficient q := by
    apply coefficient_eq_of_evaluations
    intro t ht
    dsimp only at hp
    rw [hp t ht, unitJones_linearColorFixedDeterminant w knot unit t ht]
    unfold q
    rw [evaluate_addShift _ ht]
    simp [evaluate,k,n,Rat.zero_add]
  rw [← x, weightedEval_congr f (congrFun eq)]
  unfold q
  rw [weightedEval_addShift _ add, weightedEval_nil, Ring.intCast_one, Semiring.one_mul]
  unfold k n
  grind only

end Jones.TL₄.ColorSpecialization
