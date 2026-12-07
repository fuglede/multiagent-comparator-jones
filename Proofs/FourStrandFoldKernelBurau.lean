import Proofs.FourStrandCyclicFoldKernel

/-!
# Burau specialization of the two folding-kernel generators

Outside `t = 0, -1`, a fixed eigenbasis for the first generator
separates the two reciprocal eigenvalues from the fixed direction.
The second generator uses the middle-generator image of that basis.
-/

namespace Jones.TL₄

open Lean.Grind SparseLaurent

private theorem word2_replicate (s : Sign) (n : Nat) (t : Rat) (ht : t ≠ 0) (u : Column3 Rat) :
    burauWord t t⁻¹ (List.replicate n (foldKernelSecondWord s)).flatten u =
      burauGenerator t t⁻¹ ⟨1,.positive⟩
        (burauWord t t⁻¹ (List.replicate n (foldKernelFirstWord s)).flatten
          (burauGenerator t t⁻¹ ⟨1,.negative⟩ u)) := by
  have invT : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have cancel (v : Column3 Rat) :
      burauGenerator t t⁻¹ ⟨1,.negative⟩ (burauGenerator t t⁻¹ ⟨1,.positive⟩ v) = v := by
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> simp [burauGenerator] <;> grind
  have cancel' (v : Column3 Rat) :
      burauGenerator t t⁻¹ ⟨1,.positive⟩ (burauGenerator t t⁻¹ ⟨1,.negative⟩ v) = v := by
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> simp [burauGenerator] <;> grind
  induction n with
  | zero => exact (cancel' u).symm
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons,
      standardBurauWord_append,ih,standardBurauWord_append]
    simp only [foldKernelSecondWord,standardBurauWord_append,burauWord,cancel]

private def mixedTrace (t x y z w : Rat) : Rat :=
  let entry (i : Fin 3) := foldKernelEigenTransform t x y
    (burauGenerator t t⁻¹ ⟨1,.positive⟩
      (foldKernelEigenTransform t z w
        (burauGenerator t t⁻¹ ⟨1,.negative⟩
          (burauWord t t⁻¹ (fifthPowerReferenceSeed .positive) (supported i 1))))) i
  entry 0 + entry 1 + entry 2

/-- The seed with a power of the first generator, a power of the second,
and the positive reference, in that product order. -/
def twoRunKernelSeed (s h : Sign) (n m : Nat) : BraidWord 3 :=
  (List.replicate n (foldKernelFirstWord s)).flatten ++
    (List.replicate m (foldKernelSecondWord h)).flatten ++ fifthPowerReferenceSeed .positive

private theorem twoRunKernelSeed_trace (t : Rat) (ht : t ≠ 0) (h1 : t ≠ -1)
    (s h : Sign) (n m : Nat) :
    let p : Int := s.exponent*n
    let q : Int := h.exponent*m
    standardBurauTrace t t⁻¹ (twoRunKernelSeed s h n m) =
      mixedTrace t ((-t)^(-p)) ((-t)^p) ((-t)^(-q)) ((-t)^q) := by
  simp only [twoRunKernelSeed,standardBurauTrace,standardBurauWord_append,burauWord_foldKernelFirstPower_eigen t ht h1,
    word2_replicate _ _ t ht,mixedTrace]

private theorem mixedTrace_scaled (t x y z w : Rat) (ht : t ≠ 0) (h1 : t ≠ -1) :
    (t+1)*(t+1)*(mixedTrace t x y z w+t*t) =
      -t*(t*t+1)*(x*z+y*w) - t*(t*t+1)*(t-1)*(x+w) - t*t*(t-1)*x*w
        + t*t*(t*t+1)*(t-1)*(z+y) - t*t*t*t*(t-1)*y*z
        + t*t*(3-t)*(t*t+1) := by
  have invT : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have invPlus : ((t+1):Rat)*(t+1)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  simp [mixedTrace,foldKernelEigenTransform,burauGenerator,burauWord,fifthPowerReferenceSeed,fifthPowerExampleSeed,
    supported]
  grind

private def shiftTerms (d : Int) (terms : Polynomial) : Polynomial :=
  terms.map fun (e,a) => (d+e,a)

private def traceDifference (p q : Int) : Polynomial :=
  shiftTerms (-p-q) [(1,1),(3,1)] ++
  shiftTerms (-p) [(1,-1),(2,-1),(3,-1),(4,-1)] ++
  shiftTerms (-p+q) [(2,1),(3,1)] ++
  shiftTerms (-q) [(2,-1),(3,-1),(4,-1),(5,-1)] ++
  [(2,3),(3,1),(4,3),(5,1)] ++
  shiftTerms q [(1,-1),(2,-1),(3,-1),(4,-1)] ++
  shiftTerms (p-q) [(4,1),(5,1)] ++
  shiftTerms p [(2,-1),(3,-1),(4,-1),(5,-1)] ++
  shiftTerms (p+q) [(1,1),(3,1)]

private theorem evaluate_append (u : Rat) (p q : Polynomial) :
    evaluate u (p++q) = evaluate u p+evaluate u q := by
  induction p with
  | nil => simp [evaluate,Rat.zero_add]
  | cons da p ih =>
    obtain ⟨d,a⟩ := da
    simp only [List.cons_append,evaluate,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Rat.add_assoc]

private theorem evaluate_shiftTerms (u : Rat) (hu : u ≠ 0) (d : Int) (terms : Polynomial) :
    evaluate u (shiftTerms d terms) = u^d*evaluate u terms := by
  induction terms with
  | nil => simp [shiftTerms,evaluate,Rat.mul_zero]
  | cons ea terms ih =>
    obtain ⟨e,a⟩ := ea
    simp only [shiftTerms,List.map_cons,evaluate,List.sum_cons] at ih ⊢
    rw [ih,Rat.zpow_add hu]
    grind

private theorem traceDifference_eval (u : Rat) (hu : u ≠ 0) (p q : Int) :
    evaluate u (traceDifference p q) =
      (-u+1)*(-u+1)*(mixedTrace (-u) (u^(-p)) (u^p) (u^(-q)) (u^q)+(-u)*(-u)) := by
  by_cases uOne : u = 1
  · subst u
    have natPowOne (k : Nat) : (1:Rat)^k = 1 := by
      induction k with
      | zero => exact Rat.pow_zero _
      | succ k ih => rw [Rat.pow_succ,ih,Rat.mul_one]
    have powOne (k : Int) : (1:Rat)^k = 1 := by
      cases k with
      | ofNat j => exact natPowOne j
      | negSucc j =>
        change (1:Rat)^(-((j+1:Nat):Int)) = 1
        rw [Rat.zpow_neg,Rat.zpow_natCast,natPowOne]
        decide +kernel
    have vanish : (-1:Rat)+1 = 0 := by decide +kernel
    simp [traceDifference,shiftTerms,evaluate,powOne,vanish,Rat.zero_mul]
    decide +kernel
  have tNonzero : -u ≠ 0 := by grind
  have tNotNegOne : -u ≠ -1 := by grind
  rw [mixedTrace_scaled _ _ _ _ _ tNonzero tNotNegOne]
  simp only [traceDifference,evaluate_append,evaluate_shiftTerms _ hu]
  rw [show -p-q = -p + -q by omega, show p-q = p + -q by omega,
    Rat.zpow_add hu (-p) (-q),Rat.zpow_add hu (-p) q,Rat.zpow_add hu p (-q),Rat.zpow_add hu p q]
  have powTwo : u^(2:Int) = u*u := by change u^(2:Nat) = _; rw [Rat.pow_succ,Rat.pow_one]
  have powThree : u^(3:Int) = (u*u)*u := by
    change u^(3:Nat) = _
    rw [Rat.pow_succ]
    exact congrArg (·*u) powTwo
  have powFour : u^(4:Int) = ((u*u)*u)*u := by
    change u^(4:Nat) = _
    rw [Rat.pow_succ]
    exact congrArg (·*u) powThree
  have powFive : u^(5:Int) = (((u*u)*u)*u)*u := by
    change u^(5:Nat) = _
    rw [Rat.pow_succ]
    exact congrArg (·*u) powFour
  simp [evaluate,Rat.zpow_one,powTwo,powThree,powFour,powFive]
  grind

private theorem traceDifference_nonzero (p q : Int) (p0 : p ≠ 0) (p1 : p ≠ -1)
    (q0 : q ≠ 0) (q1 : q ≠ 1) : coefficient (traceDifference p q) ≠ coefficient [] := by
  have lowP : p ≤ -2 ∨ 1 ≤ p := by omega
  have lowQ : q ≤ -1 ∨ 2 ≤ q := by omega
  have corner : ∃ e, coefficient (traceDifference p q) e = 1 := by
    rcases lowP with lp | hp <;> rcases lowQ with lq | hq
    · refine ⟨1+p+q,?_⟩
      simp [coefficient,traceDifference,shiftTerms]
      simp (disch := omega) only [ite_eq_left,ite_eq_right] <;> decide
    · refine ⟨3-p+q,?_⟩
      simp [coefficient,traceDifference,shiftTerms]
      simp (disch := omega) only [ite_eq_left,ite_eq_right] <;> decide
    · refine ⟨5+p-q,?_⟩
      simp [coefficient,traceDifference,shiftTerms]
      simp (disch := omega) only [ite_eq_left,ite_eq_right] <;> decide
    · refine ⟨1-p-q,?_⟩
      simp [coefficient,traceDifference,shiftTerms]
      simp (disch := omega) only [ite_eq_left,ite_eq_right] <;> decide
  obtain ⟨e,nonzero⟩ := corner
  intro h
  have zero := congrFun h e
  rw [nonzero] at zero
  exact (by decide : (1:Int) ≠ 0) zero

/-- The required standard trace leaves only four cases for the two
signed exponents in this product order. -/
theorem twoRunKernelSeed_trace_exponents (s h : Sign) (n m : Nat)
    (trace : coefficient (standardTracePolynomial (twoRunKernelSeed s h n m)) = coefficient [(2,-1)]) :
    let p : Int := s.exponent*n
    let q : Int := h.exponent*m
    p = 0 ∨ p = -1 ∨ q = 0 ∨ q = 1 := by
  dsimp only
  let p : Int := s.exponent*n
  let q : Int := h.exponent*m
  by_cases outside : p = 0 ∨ p = -1 ∨ q = 0 ∨ q = 1
  · exact outside
  exfalso
  have zero : coefficient (traceDifference p q) = coefficient [] := by
    apply coefficient_eq_of_positive_evaluations
    intro u positive
    have hu : u ≠ 0 := Rat.ne_of_gt positive
    rw [traceDifference_eval u hu]
    by_cases uOne : u = 1
    · subst u
      have vanish : (-1:Rat)+1 = 0 := by decide +kernel
      rw [vanish,Rat.zero_mul,Rat.zero_mul]
      rfl
    · have hNonzero : -u ≠ 0 := by grind
      have hNegOne : -u ≠ -1 := by grind
      have sample := evaluate_congr (-u) (congrFun trace)
      rw [evaluate_standardTracePolynomial (-u) hNonzero,
        twoRunKernelSeed_trace (-u) hNonzero hNegOne s h n m, Rat.neg_neg] at sample
      change mixedTrace (-u) (u^(-p)) (u^p) (u^(-q)) (u^q) = _ at sample
      have evalMonomial : evaluate (-u) [(2,-1)] = -((-u)*(-u)) := by
        change ((-1:Rat)*(-u)^(2:Nat)+0) = _
        rw [Rat.pow_succ,Rat.pow_one,Rat.add_zero]
        grind
      rw [sample,evalMonomial,Rat.neg_add_cancel,Rat.mul_zero]
      rfl
  exact traceDifference_nonzero p q (by omega) (by omega) (by omega) (by omega) zero

end Jones.TL₄
