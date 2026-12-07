import Proofs.FourStrandLongKernelRuns
import Proofs.FourStrandTwoRunKernel

/-!
# The first Burau trace derivative on the folding kernel

At parameter minus one the kernel generators act as translations in a
basis whose first vector is fixed. Two coordinates of the derivative
of that fixed vector add linearly. The trace derivative of a kernel
factor followed by the positive reference also records the signed
number of first-generator letters preceding second-generator letters.
-/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind SparseLaurent LaurentCornerMatrix
open MatrixTraceDerivatives (FirstJet jetValue_add jetSlope_add jetSlope_mul)
attribute [local instance] Lean.Grind.Ring.intCast

/-- A signed letter from the folding kernel, with `true` for the second generator. -/
abbrev KernelLetter := Bool × Sign

/-- The first and second exponent sums and the signed count of first letters
occurring before second letters. -/
structure KernelMoments where
  firstSum : Int
  secondSum : Int
  orderedPairs : Int

def KernelMoments.prepend (g : KernelLetter) (m : KernelMoments) : KernelMoments :=
  if g.1 then ⟨m.firstSum,m.secondSum+g.2.exponent,m.orderedPairs⟩
  else ⟨m.firstSum+g.2.exponent,m.secondSum,m.orderedPairs+g.2.exponent*m.secondSum⟩

def kernelMoments : List KernelLetter → KernelMoments
  | [] => ⟨0,0,0⟩
  | g::gs => (kernelMoments gs).prepend g

def kernelLettersWord (letters : List KernelLetter) : BraidWord 3 :=
  letters.flatMap (fun g => kernelWord g.1 g.2)

private abbrev Jet := FirstJet Int

private theorem jet_ext {a b : Jet} (value : a.value = b.value) (slope : a.slope = b.slope) : a = b := by
  cases a; cases b; congr

private theorem jetValue_mul (a b : Jet) : (a*b).value = a.value*b.value := rfl

@[local simp] private theorem value_zero : (0 : Jet).value = 0 := rfl
@[local simp] private theorem slope_zero : (0 : Jet).slope = 0 := rfl
@[local simp] private theorem value_one : (1 : Jet).value = 1 := rfl
@[local simp] private theorem slope_one : (1 : Jet).slope = 0 := rfl

/-- The value of the Laurent monomial of exponent `k` at minus one. -/
def minusOneSign (k : Int) : Int := if k%2=0 then 1 else -1

/-- Evaluation at minus one multiplies when exponents add. -/
theorem minusOneSign_add (a b : Int) : minusOneSign (a+b) = minusOneSign a*minusOneSign b := by
  unfold minusOneSign
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0
  · simp [ha,hb,show (a+b)%2=0 by omega]
  · simp [ha,hb,show (a+b)%2≠0 by omega]
  · simp [ha,hb,show (a+b)%2≠0 by omega]
  · simp [ha,hb,show (a+b)%2=0 by omega]

private def monomialJet (e : Int) : Jet := ⟨minusOneSign e,-e*minusOneSign e⟩

private theorem monomialJet_add (a b : Int) : monomialJet (a+b) = monomialJet a*monomialJet b := by
  apply jet_ext
  · exact minusOneSign_add a b
  · change -(a+b)*minusOneSign (a+b) =
      minusOneSign a*(-b*minusOneSign b)+(-a*minusOneSign a)*minusOneSign b
    rw [minusOneSign_add]
    grind only

private def t : Jet := ⟨-1,1⟩
private def ti : Jet := ⟨-1,-1⟩

private theorem trace_jet_eval (w : BraidWord 3) :
    weightedEval monomialJet (standardTracePolynomial w) = standardBurauTrace t ti w :=
  (evaluate_tracePolynomials_by (weightedEval monomialJet) monomialJet rfl
    (weightedEval_addShift monomialJet monomialJet_add) rfl rfl w).1

private def row (a b c : Jet) (j : Fin 3) : Jet := if j = 0 then a else if j = 1 then b else c
private def rows (a b c : Fin 3 → Jet) (i j : Fin 3) : Jet := if i = 0 then a j else if i = 1 then b j else c j

private def jetBasis : Matrix Jet := rows (row 1 0 0) (row 0 1 0) (row 1 0 1)
private def dual : Matrix Jet := rows (row 1 0 0) (row 0 1 0) (row (-1) 0 1)

private theorem basis_dual : mul jetBasis dual = identity := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> rfl

private theorem dual_basis : mul dual jetBasis = identity := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> rfl

private def jetMatrix (w : BraidWord 3) : Matrix Jet := mul (mul dual (burauMatrix t ti w)) jetBasis

private theorem jetMatrix_nil : jetMatrix [] = identity := by
  change mul (mul dual identity) jetBasis = identity
  rw [mul_identity,dual_basis]

private theorem jetMatrix_append (u v : BraidWord 3) : jetMatrix (u++v) = mul (jetMatrix u) (jetMatrix v) := by
  unfold jetMatrix
  rw [burauMatrix_append]
  symm
  calc
    mul (mul (mul dual (burauMatrix t ti u)) jetBasis) (mul (mul dual (burauMatrix t ti v)) jetBasis) =
        mul (mul dual (burauMatrix t ti u)) (mul (mul (mul jetBasis dual) (burauMatrix t ti v)) jetBasis) := by
      simp only [LaurentCornerMatrix.mul_assoc]
    _ = _ := by rw [basis_dual,identity_mul]; simp only [LaurentCornerMatrix.mul_assoc]

private theorem trace_jetMatrix (w : BraidWord 3) : trace (jetMatrix w) = standardBurauTrace t ti w := by
  rw [jetMatrix,trace_mul_comm _ jetBasis,← LaurentCornerMatrix.mul_assoc,basis_dual,identity_mul,burauMatrix_trace]

private def referenceData : Matrix Jet :=
  rows (row ⟨1,-1⟩ ⟨-1,1⟩ ⟨2,-3⟩) (row ⟨0,1⟩ ⟨-1,1⟩ ⟨1,-1⟩) (row 0 0 ⟨-1,2⟩)

private def letterData (g : KernelLetter) : Matrix Jet :=
  match g with
  | (false,.positive) => rows (row ⟨1,1⟩ ⟨-1,-1⟩ 0) (row 0 1 0) (row ⟨0,-2⟩ ⟨0,2⟩ ⟨1,-1⟩)
  | (false,.negative) => rows (row ⟨1,-1⟩ 1 0) (row 0 1 0) (row ⟨0,2⟩ 0 ⟨1,1⟩)
  | (true,.positive) => rows (row ⟨1,2⟩ ⟨-1,-2⟩ ⟨1,2⟩) (row ⟨0,-2⟩ ⟨1,1⟩ ⟨0,-2⟩)
      (row ⟨0,-2⟩ ⟨0,2⟩ ⟨1,-3⟩)
  | (true,.negative) => rows (row ⟨1,-2⟩ ⟨1,1⟩ ⟨-1,-1⟩) (row ⟨0,2⟩ ⟨1,1⟩ 0)
      (row ⟨0,2⟩ 0 ⟨1,1⟩)

private theorem reference_data : jetMatrix (fifthPowerReferenceSeed .positive) = referenceData := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    apply jet_ext <;> decide +kernel

private theorem letter_data (g : KernelLetter) : jetMatrix (kernelWord g.1 g.2) = letterData g := by
  funext i j
  obtain ⟨side,s⟩ := g
  cases side <;> cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    apply jet_ext <;> decide +kernel

private def translation (m : KernelMoments) (i j : Fin 3) : Int :=
  if i = 0 ∧ j = 1 then -m.firstSum-m.secondSum
  else if i = 0 ∧ j = 2 then m.secondSum
  else if i = j then 1 else 0

private def traceFormula (m : KernelMoments) : Int :=
  (m.firstSum-m.secondSum-1)*(m.firstSum-m.secondSum-1)+1+8*m.orderedPairs

private structure State (a : Matrix Jet) (m : KernelMoments) : Prop where
  value : ∀ i j, (a i j).value = translation m i j
  lowerSlope₁ : (a 1 0).slope = -2*m.secondSum
  lowerSlope₂ : (a 2 0).slope = -2*m.firstSum-2*m.secondSum
  traceSlope : (trace (mul a referenceData)).slope = traceFormula m

private theorem State.one : State identity ⟨0,0,0⟩ := by
  constructor
  · intro i j
    rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem State.prepend {a : Matrix Jet} {m : KernelMoments} (valid : State a m)
    (g : KernelLetter) : State (mul (letterData g) a) (m.prepend g) := by
  obtain ⟨side,s⟩ := g
  have old := valid.traceSlope
  simp [trace,mul,jetSlope_add,jetSlope_mul,referenceData,rows,row,valid.value,valid.lowerSlope₁,valid.lowerSlope₂,
    translation,traceFormula] at old
  constructor
  · intro i j
    cases side <;> cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
      simp [mul,jetValue_add,jetValue_mul,letterData,rows,row,valid.value,translation,KernelMoments.prepend,Sign.exponent] <;>
      grind only
  · cases side <;> cases s <;>
      simp [mul,jetSlope_add,jetSlope_mul,letterData,rows,row,valid.value,valid.lowerSlope₁,valid.lowerSlope₂,
        translation,KernelMoments.prepend,Sign.exponent] <;> grind only
  · cases side <;> cases s <;>
      simp [mul,jetSlope_add,jetSlope_mul,letterData,rows,row,valid.value,valid.lowerSlope₁,valid.lowerSlope₂,
        translation,KernelMoments.prepend,Sign.exponent] <;> grind only
  · cases side <;> cases s <;>
      simp [trace,mul,jetValue_add,jetValue_mul,jetSlope_add,jetSlope_mul,letterData,referenceData,rows,row,
        valid.value,valid.lowerSlope₁,valid.lowerSlope₂,translation,KernelMoments.prepend,Sign.exponent,traceFormula] <;>
      grind only

private theorem word_state (letters : List KernelLetter) : State (jetMatrix (kernelLettersWord letters)) (kernelMoments letters) := by
  induction letters with
  | nil => rw [kernelLettersWord,List.flatMap_nil,jetMatrix_nil,kernelMoments]; exact State.one
  | cons g gs ih =>
    change State (jetMatrix (kernelWord g.1 g.2 ++ kernelLettersWord gs)) ((kernelMoments gs).prepend g)
    rw [jetMatrix_append,letter_data]
    exact ih.prepend g

private theorem kernelOrders_jet (letters : List KernelLetter) :
    let moments := kernelMoments letters
    (weightedEval monomialJet (standardTracePolynomial
      (kernelLettersWord letters ++ fifthPowerReferenceSeed .positive))).slope =
      (moments.firstSum-moments.secondSum-1)*(moments.firstSum-moments.secondSum-1)+1+8*moments.orderedPairs := by
  rw [trace_jet_eval,← trace_jetMatrix,jetMatrix_append,reference_data]
  exact (word_state letters).traceSlope

private theorem cast_sign (e : Int) : (minusOneSign e : Rat) = (-1 : Rat)^e := by
  by_cases even : e%2=0
  · have eq : e = 2*(e/2) := by omega
    calc
      (minusOneSign e : Rat) = 1 := by simp [minusOneSign,even]
      _ = (-1 : Rat)^(2*(e/2)) := (minusOne_evenExponent _).symm
      _ = _ := congrArg (fun n : Int => (-1 : Rat)^n) eq.symm
  · have eq : e = 2*(e/2)+1 := by omega
    calc
      (minusOneSign e : Rat) = -1 := by simp [minusOneSign,even]
      _ = (-1 : Rat)^(2*(e/2)+1) := by
        rw [Rat.zpow_add (by decide : (-1 : Rat) ≠ 0),minusOne_evenExponent,Rat.zpow_one,Rat.one_mul]
      _ = _ := congrArg (fun n : Int => (-1 : Rat)^n) eq.symm

private theorem weighted_slope_cast (p : Polynomial) :
    ((weightedEval monomialJet p).slope : Rat) = derivativeAtMinusOne p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e,c⟩ := term
    have signShift : minusOneSign (e-1) = -minusOneSign e := by
      rw [show e-1=e+(-1) by omega,minusOneSign_add]
      change minusOneSign e*(-1) = -minusOneSign e
      omega
    have deriv : -e*minusOneSign e = e*minusOneSign (e-1) := by rw [signShift]; grind only
    change ((c*(-e*minusOneSign e)+0*minusOneSign e+(weightedEval monomialJet p).slope : Int) : Rat) =
      ((e*c : Int):Rat)*(-1 : Rat)^(e-1)+derivativeAtMinusOne p
    simp only [deriv,Int.zero_mul,Int.add_zero,Rat.intCast_add,Rat.intCast_mul,cast_sign,ih]
    grind only

/-- The first trace derivative at minus one is a quadratic in the
exponent difference and a linear function of the signed ordered pairs. -/
theorem kernelOrders_trace_derivative (letters : List KernelLetter) :
    let moments := kernelMoments letters
    derivativeAtMinusOne (standardTracePolynomial
      (kernelLettersWord letters ++ fifthPowerReferenceSeed .positive)) =
      ((moments.firstSum-moments.secondSum-1)*(moments.firstSum-moments.secondSum-1)+1+8*moments.orderedPairs : Int) := by
  rw [← weighted_slope_cast,kernelOrders_jet]

/-- The unit-Jones standard trace forces an exact relation between the
signed ordered pairs and the exponent difference. -/
theorem kernelOrders_equation_of_standardTrace (letters : List KernelLetter)
    (traceEq : coefficient (standardTracePolynomial (kernelLettersWord letters ++ fifthPowerReferenceSeed .positive)) =
      coefficient [(2,-1)]) :
    let m := kernelMoments letters
    (m.firstSum-m.secondSum-1)*(m.firstSum-m.secondSum-1)+8*m.orderedPairs = 1 := by
  have equal := weightedEval_congr monomialJet (congrFun traceEq)
  have slopes := congrArg FirstJet.slope equal
  have sample : (weightedEval monomialJet [(2,-1)]).slope = 2 := by decide +kernel
  rw [kernelOrders_jet,sample] at slopes
  dsimp only at slopes ⊢
  omega

/-- Every word in the signed kernel generators lies in the folding kernel. -/
theorem kernelLettersWord_generated (letters : List KernelLetter) : GeneratedFoldKernel (ArtinWord.ofWord (kernelLettersWord letters)) := by
  induction letters with
  | nil => exact .one
  | cons g gs ih =>
    change GeneratedFoldKernel (ArtinWord.ofWord (kernelWord g.1 g.2 ++ kernelLettersWord gs))
    rw [ArtinWord.ofWord_append]
    obtain ⟨side,s⟩ := g
    cases side
    · change GeneratedFoldKernel (ArtinWord.ofWord (foldKernelFirstWord s)*_)
      rw [ofWord_foldKernelFirstWord]
      cases s
      · exact .mul .first ih
      · exact .mul (.inv .first) ih
    · change GeneratedFoldKernel (ArtinWord.ofWord (foldKernelSecondWord s)*_)
      rw [ofWord_foldKernelSecondWord]
      cases s
      · exact .mul .second ih
      · exact .mul (.inv .second) ih

/-- The ordered-pair equation holds for any representative whose
positive-reference kernel factor is given by the signed letters. -/
theorem kernelOrders_equation_of_unitJones (v : BraidWord 3) (letters : List KernelLetter)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (kernelLettersWord letters ++ fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let m := kernelMoments letters
    (m.firstSum-m.secondSum-1)*(m.firstSum-m.secondSum-1)+8*m.orderedPairs = 1 := by
  let seed := kernelLettersWord letters ++ fifthPowerReferenceSeed .positive
  have cyclic : ArtinWord.Cyclic (ArtinWord.ofWord v) (ArtinWord.ofWord seed) := factor ▸ .refl _
  have move := signedFullTwist_power_markov_of_cyclic cyclic (-2) 5
  have traceEq := (normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor
    .positive seed (kernelLettersWord_generated letters) (ArtinWord.ofWord_append _ _)).mp
    ((jonesCoefficient_markov move).symm.trans unit)
  exact kernelOrders_equation_of_standardTrace letters traceEq

/-- The signed ordered-pair count is nonpositive for a unit-Jones
normalized fifth power. -/
theorem kernelOrders_orderedPairs_nonpos_of_unitJones (v : BraidWord 3) (letters : List KernelLetter)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (kernelLettersWord letters ++ fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    (kernelMoments letters).orderedPairs ≤ 0 := by
  let m := kernelMoments letters
  let diff := m.firstSum-m.secondSum-1
  have equation : diff*diff+8*m.orderedPairs = 1 := kernelOrders_equation_of_unitJones v letters factor unit
  have square : 0 ≤ diff*diff := by
    by_cases nonneg : 0 ≤ diff
    · exact Int.mul_nonneg nonneg nonneg
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  change m.orderedPairs ≤ 0
  omega

private def secondCount (letters : List KernelLetter) : Nat := (letters.filter Prod.fst).length

private theorem second_sum_of_fixed_signs (s h : Sign) (letters : List KernelLetter)
    (fixed : ∀ g ∈ letters, g.2 = if g.1 then h else s) :
    (kernelMoments letters).secondSum = h.exponent*(secondCount letters:Int) := by
  induction letters with
  | nil => simp [kernelMoments,secondCount]
  | cons g gs ih =>
    have tail := ih (fun c mem => fixed c (List.mem_cons_of_mem _ mem))
    have head := fixed g (by simp)
    obtain ⟨side,sg⟩ := g
    cases side
    · change sg = s at head
      subst sg
      simpa [kernelMoments,KernelMoments.prepend,secondCount] using tail
    · change sg = h at head
      subst sg
      simp [kernelMoments,KernelMoments.prepend,secondCount,Int.mul_add,Int.add_comm] at tail ⊢
      simp [tail] <;> grind only

private theorem order_of_fixed_signs (s h : Sign) (letters : List KernelLetter)
    (fixed : ∀ g ∈ letters, g.2 = if g.1 then h else s) :
    0 ≤ (s.exponent*h.exponent)*(kernelMoments letters).orderedPairs ∧
      ((kernelMoments letters).orderedPairs = 0 →
        ∃ n m : Nat, letters = List.replicate n (true,h) ++ List.replicate m (false,s)) := by
  induction letters with
  | nil => exact ⟨by simp [kernelMoments],fun _ => ⟨0,0,rfl⟩⟩
  | cons g gs ih =>
    have tailFixed : ∀ c ∈ gs, c.2 = if c.1 then h else s := fun c mem => fixed c (List.mem_cons_of_mem _ mem)
    obtain ⟨tailNonneg,tailOrder⟩ := ih tailFixed
    have head := fixed g (by simp)
    obtain ⟨side,sg⟩ := g
    cases side
    · change sg = s at head
      subst sg
      have pairs : (s.exponent*h.exponent)*(kernelMoments ((false,s)::gs)).orderedPairs =
          (s.exponent*h.exponent)*(kernelMoments gs).orderedPairs+(secondCount gs:Int) := by
        change (s.exponent*h.exponent)*((kernelMoments gs).orderedPairs+s.exponent*(kernelMoments gs).secondSum) = _
        rw [second_sum_of_fixed_signs s h gs tailFixed]
        cases s <;> cases h <;> simp [Sign.exponent] <;> grind only
      refine ⟨by rw [pairs]; omega,?_⟩
      intro zero
      rw [zero,Int.mul_zero] at pairs
      have noSecond : secondCount gs = 0 := by omega
      have zeroTail : (kernelMoments gs).orderedPairs = 0 := by
        have product : (s.exponent*h.exponent)*(kernelMoments gs).orderedPairs = 0 := by omega
        cases s <;> cases h <;> simpa [Sign.exponent] using product
      obtain ⟨n,m,shape⟩ := tailOrder zeroTail
      have exactCount : secondCount gs = n := by
        rw [shape]
        simp [secondCount,List.filter_append]
      have none : n = 0 := by omega
      refine ⟨0,m+1,?_⟩
      rw [List.replicate_zero,List.nil_append,List.replicate_succ]
      exact congrArg ((false,s)::·) (by simpa [none] using shape)
    · change sg = h at head
      subst sg
      change 0 ≤ (s.exponent*h.exponent)*(kernelMoments gs).orderedPairs ∧
        ((kernelMoments gs).orderedPairs = 0 → _)
      refine ⟨tailNonneg,fun zero => ?_⟩
      obtain ⟨n,m,shape⟩ := tailOrder zero
      refine ⟨n+1,m,?_⟩
      rw [List.replicate_succ,List.cons_append,← shape]

/-- With a fixed sign for each generator, a vanishing ordered-pair count
forces all second-generator letters to precede the first-generator letters. -/
theorem kernelOrders_shape_of_zero_of_fixed_signs (s h : Sign) (letters : List KernelLetter)
    (fixed : ∀ g ∈ letters, g.2 = if g.1 then h else s)
    (zero : (kernelMoments letters).orderedPairs = 0) :
    ∃ n m : Nat, letters = List.replicate n (true,h) ++ List.replicate m (false,s) :=
  (order_of_fixed_signs s h letters fixed).2 zero

theorem kernelLettersWord_replicate (g : KernelLetter) (n : Nat) :
    kernelLettersWord (List.replicate n g) = (List.replicate n (kernelWord g.1 g.2)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change kernelWord g.1 g.2 ++ kernelLettersWord (List.replicate n g) =
      kernelWord g.1 g.2 ++ (List.replicate n (kernelWord g.1 g.2)).flatten
    rw [ih]

theorem kernelLettersWord_append (u v : List KernelLetter) :
    kernelLettersWord (u++v) = kernelLettersWord u++kernelLettersWord v := by
  simp [kernelLettersWord,List.flatMap_append]

/-- A factor involving only positive kernel letters or only negative
kernel letters gives unknot closure whenever its normalized fifth power
has unit Jones. It may have any number of runs of any length. -/
theorem normalized_fifthPower_isUnknot_of_uniform_kernel_letters
    (v : BraidWord 3) (letters : List KernelLetter) (s : Sign) (uniform : ∀ g ∈ letters, g.2 = s)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (kernelLettersWord letters ++ fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  have nonpos := kernelOrders_orderedPairs_nonpos_of_unitJones v letters factor unit
  have fixed (g : KernelLetter) (mem : g ∈ letters) : g.2 = if g.1 then s else s := by
    simpa using uniform g mem
  obtain ⟨orientedNonneg,order⟩ := order_of_fixed_signs s s letters fixed
  have nonneg : 0 ≤ (kernelMoments letters).orderedPairs := by
    cases s <;> simpa [Sign.exponent] using orientedNonneg
  obtain ⟨n,r,shape⟩ := order (Int.le_antisymm nonpos nonneg)
  apply normalized_fifthPower_isUnknot_of_reverse_twoRun_kernel_factor v s s r n ?_ unit
  rwa [shape,kernelLettersWord_append,kernelLettersWord_replicate,kernelLettersWord_replicate,ArtinWord.ofWord_append,
    ArtinWord.ofWord_append] at factor

/-- Uniform signed letters in the mirrored kernel give the corresponding
negative-reference unknot result. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_uniform_kernel_letters
    (v : BraidWord 3) (letters : List KernelLetter) (s : Sign) (uniform : ∀ g ∈ letters, g.2 = s)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) =
      ArtinWord.ofWord (kernelLettersWord letters ++ fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro target targetUnit
  exact normalized_fifthPower_isUnknot_of_uniform_kernel_letters (v.map Crossing.mirror)
    letters s uniform factor targetUnit

end Jones.TL₄.FoldKernelTransfer
