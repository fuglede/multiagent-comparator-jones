import Proofs.FourStrandFifthPowerMirror
import Proofs.ThreeStrandBurauSpecialization
import Proofs.ThreeStrandBurauDetection

/-!
The folded image of a normalized unit-Jones fifth-power seed has
parabolic three-strand Burau monodromy. Its cyclic Artin class is a
central power times a power of one generator.
-/

namespace Jones.TL₄

open Lean.Grind SparseLaurent
open ArtinWord (ofWord Cyclic generator)
open BurauNormalForm (Matrix crossingMatrix reducedBurau fullTwists atFour atMinusOne absoluteTrace)

private def applyMatrix {K : Type} [CommRing K] (m : Matrix K) (u : Column2 K) : Column2 K
  | .parallel => m.a*u .parallel+m.b*u .nested
  | .nested => m.c*u .parallel+m.d*u .nested

private theorem applyMatrix_mul {K : Type} [CommRing K] (a b : Matrix K) (u : Column2 K) :
    applyMatrix (a*b) u = applyMatrix a (applyMatrix b u) := by
  funext j
  cases j <;> simp only [applyMatrix, Matrix.mul_eq, Matrix.product] <;> grind only

private theorem applyMatrix_generator {K : Type} [CommRing K] (t ti : K) (c : Crossing 2) (u : Column2 K) :
    applyMatrix (crossingMatrix t ti c) u = burauGenerator2 t ti c u := by
  funext j
  cases j <;> cases hs : c.sign <;> by_cases hi : c.index.val = 0 <;>
    simp [applyMatrix,crossingMatrix,burauGenerator2,hs,hi] <;> grind only

private theorem reducedBurau_generator {K : Type} [CommRing K] (t ti : K) (inv : t*ti = 1) (c : Crossing 2) :
    reducedBurau t ti inv (generator c.index c.sign) = crossingMatrix t ti c := by
  cases c
  exact Matrix.mul_one _

private theorem foldedBurauWord_matrix {K : Type} [CommRing K] (t ti : K) (inv : t*ti = 1)
    (w : BraidWord 3) (u : Column2 K) :
    foldedBurauWord t ti w u = applyMatrix (reducedBurau t ti inv (ofWord (w.map foldCrossing))) u := by
  induction w with
  | nil =>
    funext j
    cases j <;> simp [foldedBurauWord,applyMatrix,Matrix.one_eq,Matrix.scalar] <;> grind only
  | cons c w ih =>
    rw [foldedBurauWord,ih,List.map_cons,ArtinWord.ofWord_cons,BurauNormalForm.reducedBurau_mul,
      reducedBurau_generator,applyMatrix_mul,applyMatrix_generator]

/-- The folded four-strand trace is the reduced Burau trace of the
three-strand image, at both reciprocal parameters. -/
theorem foldedBurauTrace_eq_threeStrand_trace {K : Type} [CommRing K] (t ti : K) (inv : t*ti = 1)
    (w : BraidWord 3) : foldedBurauTrace t ti w = (reducedBurau t ti inv (ofWord (w.map foldCrossing))).trace := by
  simp only [foldedBurauTrace,foldedBurauWord_matrix t ti inv,applyMatrix, Matrix.trace]
  simp [supported] <;> grind only

/-- A seed of a normalized unit-writhe fifth power with unit Jones
polynomial has a folded three-strand representative consisting of a
full-twist power and a power of a single crossing. -/
theorem normalized_fifthPower_seed_folded_generator_form
    (s : Sign) (w : BraidWord 3) (wr : writhe w = 5*s.exponent)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    ∃ (d : Int) (c : Crossing 2) (k : Nat),
      Cyclic (ofWord (w.map foldCrossing)) (fullTwists d * ofWord (List.replicate k c)) := by
  apply BurauNormalForm.exists_trace_two_generator_form
  have trace := ((normalized_fifthPower_unitJones_iff_seed_traces_signed s w wr).mp unit).2
  have atNegOne : foldedBurauTrace (-1 : Rat) (-1) w = -2 := by
    have evaluation := evaluate_foldedTracePolynomial (-1) (by decide) w
    rw [show (-1 : Rat)⁻¹ = -1 by decide +kernel] at evaluation
    rw [← evaluation,evaluate_congr (-1) (congrFun trace)]
    cases s <;> decide +kernel
  have exactTrace : (atMinusOne (ofWord (w.map foldCrossing))).trace = -2 := by
    apply Rat.intCast_inj.mp
    rw [TL₃.cast_atMinusOne_trace, ← foldedBurauTrace_eq_threeStrand_trace (-1 : Rat) (-1) (by decide +kernel)]
    exact atNegOne
  change (atMinusOne (ofWord (w.map foldCrossing))).trace.natAbs = 2
  rw [exactTrace]
  rfl

private def matrixPower (a : Matrix Rat) : Nat → Matrix Rat
  | 0 => 1
  | n+1 => a * matrixPower a n

private theorem matrixPower_triangular (a : Matrix Rat) (h : a.b = 0 ∨ a.c = 0) (n : Nat) :
    (matrixPower a n).a = a.a^n ∧ (matrixPower a n).d = a.d^n ∧
      (a.b = 0 → (matrixPower a n).b = 0) ∧ (a.c = 0 → (matrixPower a n).c = 0) := by
  induction n with
  | zero => simp [matrixPower,Matrix.one_eq,Matrix.scalar]
  | succ n ih =>
    constructor
    · rcases h with z | z
      · simp [matrixPower,Matrix.mul_eq,Matrix.product,z,ih.1,Rat.pow_succ,Rat.mul_comm,Rat.add_zero]
      · simp [matrixPower,Matrix.mul_eq,Matrix.product,ih.2.2.2 z,ih.1,Rat.pow_succ,Rat.mul_comm,Rat.add_zero]
    constructor
    · rcases h with z | z
      · simp [matrixPower,Matrix.mul_eq,Matrix.product,ih.2.2.1 z,ih.2.1,Rat.pow_succ,Rat.mul_comm,Rat.zero_add]
      · simp [matrixPower,Matrix.mul_eq,Matrix.product,z,ih.2.1,Rat.pow_succ,Rat.mul_comm,Rat.zero_add]
    exact ⟨fun z => by simp [matrixPower,Matrix.mul_eq,Matrix.product,ih.2.2.1 z,z,Rat.add_zero],
      fun z => by simp [matrixPower,Matrix.mul_eq,Matrix.product,ih.2.2.2 z,z,Rat.add_zero]⟩

private theorem atFour_generator_replicate (c : Crossing 2) (k : Nat) :
    (atFour (ofWord (List.replicate k c))).trace = 1+(-4 : Rat)^((k : Int)*c.sign.exponent) := by
  let a := crossingMatrix (4 : Rat) (1/4) c
  have power : atFour (ofWord (List.replicate k c)) = matrixPower a k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,ArtinWord.ofWord_cons]
      change reducedBurau 4 (1/4) _ (generator c.index c.sign * ofWord (List.replicate k c)) = _
      rw [BurauNormalForm.reducedBurau_mul,reducedBurau_generator]
      exact congrArg (fun m => a*m) ih
  have q (sign : Sign) : -(if sign = .positive then (4 : Rat) else 1/4) = (-4 : Rat)^sign.exponent := by
    cases sign <;> decide +kernel
  have exp : ((-4 : Rat)^c.sign.exponent)^k = (-4 : Rat)^((k : Int)*c.sign.exponent) := by
    have eq := GeometricEvaluation.zpow_mul_exp (by decide : (-4 : Rat) ≠ 0) c.sign.exponent (k : Int)
    rw [Int.mul_comm] at eq
    exact eq
  rw [power,← exp,← q]
  by_cases zero : c.index.val = 0
  · have cZero : a.c = 0 := by cases hs : c.sign <;> simp [a,crossingMatrix,zero,hs]
    have diagonal := matrixPower_triangular a (Or.inr cZero) k
    rw [Matrix.trace,diagonal.1,diagonal.2.1]
    cases hs : c.sign <;> simp [a,crossingMatrix,zero,hs,Semiring.one_pow,Rat.add_comm]
  · have bZero : a.b = 0 := by cases hs : c.sign <;> simp [a,crossingMatrix,zero,hs]
    have diagonal := matrixPower_triangular a (Or.inl bZero) k
    rw [Matrix.trace,diagonal.1,diagonal.2.1]
    cases hs : c.sign <;> simp [a,crossingMatrix,zero,hs,Semiring.one_pow]

private theorem writhe_generator_replicate (c : Crossing 2) (k : Nat) :
    BurauNormalForm.writhe (ofWord (List.replicate k c)) = (k : Int)*c.sign.exponent := by
  have single : BurauNormalForm.writhe (generator c.index c.sign) = c.sign.exponent := by
    change BurauNormalForm.writhe (ofWord [c]) = c.sign.exponent
    rw [BurauNormalForm.writhe_ofWord]
    change c.sign.exponent+0 = c.sign.exponent
    exact Int.add_zero _
  induction k with
  | zero =>
    change (0 : Int) = (0 : Int)*c.sign.exponent
    exact (Int.zero_mul _).symm
  | succ k ih =>
    rw [List.replicate_succ,ArtinWord.ofWord_cons,BurauNormalForm.writhe_mul,ih,single,
      Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

private theorem twist64 (d : Int) : (64 : Rat)^d = (4 : Rat)^(3*d) := by
  rw [show (64 : Rat) = (4 : Rat)^(3 : Int) by decide +kernel,GeometricEvaluation.zpow_mul_exp (by decide)]

private theorem negative_trace_term (s : Sign) (d : Int) :
    (-4 : Rat)^(5*s.exponent-6*d) = -((4 : Rat)^(5*s.exponent)*((4 : Rat)^(-6*d))) := by
  have a : (-4 : Rat)^(5*s.exponent) = -(4 : Rat)^(5*s.exponent) := by cases s <;> decide +kernel
  have b : (-4 : Rat)^(-6*d) = (4 : Rat)^(-6*d) := by
    rw [← GeometricEvaluation.zpow_mul_exp (by decide : (-4 : Rat) ≠ 0),
      ← GeometricEvaluation.zpow_mul_exp (by decide : (4 : Rat) ≠ 0),
      show (-4 : Rat)^(-6 : Int) = (4 : Rat)^(-6 : Int) by decide +kernel]
  rw [Int.sub_eq_add_neg,show -(6*d) = -6*d by omega,
    Rat.zpow_add (by decide : (-4 : Rat) ≠ 0),a,b,Ring.neg_mul]

private theorem trace_twist_generator (s : Sign) (d : Int) (c : Crossing 2) (k : Nat)
    (wr : BurauNormalForm.writhe (fullTwists d * ofWord (List.replicate k c)) = 5*s.exponent) :
    (atFour (fullTwists d * ofWord (List.replicate k c))).trace =
      (64 : Rat)^d - (4 : Rat)^(5*s.exponent)*(64 : Rat)^(-d) := by
  rw [BurauNormalForm.writhe_mul,BurauNormalForm.writhe_fullTwists,writhe_generator_replicate] at wr
  have exponent : (k : Int)*c.sign.exponent = 5*s.exponent-6*d := by omega
  have mul : atFour (fullTwists d * ofWord (List.replicate k c)) =
      atFour (fullTwists d) * atFour (ofWord (List.replicate k c)) :=
    BurauNormalForm.reducedBurau_mul _ _ _ _ _
  rw [mul,BurauNormalForm.atFour_fullTwists,Matrix.trace_scalar_mul,atFour_generator_replicate,exponent,
    negative_trace_term]
  have factor : (64 : Rat)^d*(4 : Rat)^(-6*d) = (64 : Rat)^(-d) := by
    rw [twist64,twist64,← Rat.zpow_add (by decide : (4 : Rat) ≠ 0),
      show 3*d+(-6*d) = 3*(-d) by omega]
  grind only

private theorem trace_twist_strict (p : Rat) (hp : 0 < p) {d e : Int} (less : d < e) :
    (64 : Rat)^d-p*(64 : Rat)^(-d) < (64 : Rat)^e-p*(64 : Rat)^(-e) := by
  have pos := BurauNormalForm.pow64_lt_of_lt less
  have neg := BurauNormalForm.pow64_lt_of_lt (show -e < -d by omega)
  have scaled := Rat.mul_lt_mul_of_pos_left neg hp
  grind only

/-- The folded three-strand image of a normalized unit-Jones fifth-power
seed is cyclically equivalent to a full twist of the writhe sign times
one generator of the opposite sign. -/
theorem normalized_fifthPower_seed_folded_exact_form
    (s : Sign) (w : BraidWord 3) (wr : writhe w = 5*s.exponent)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    ∃ i : Fin 2, Cyclic (ofWord (w.map foldCrossing)) (fullTwists s.exponent * generator i s.flip) := by
  obtain ⟨d,c,k,move⟩ := normalized_fifthPower_seed_folded_generator_form s w wr unit
  have foldWr : BurauNormalForm.writhe (ofWord (w.map foldCrossing)) = 5*s.exponent := by
    rw [BurauNormalForm.writhe_ofWord,← wr]
    change ((w.map foldCrossing).map fun x => x.sign.exponent).sum =
      (w.map fun x => x.sign.exponent).sum
    simp [List.map_map, Function.comp_def,foldCrossing]
  have targetWr := (BurauNormalForm.writhe_cyclic move).symm.trans foldWr
  have power := trace_twist_generator s d c k targetWr
  have exactTrace : (atFour (ofWord (w.map foldCrossing))).trace =
      (64 : Rat)^s.exponent-(4 : Rat)^(5*s.exponent)*(64 : Rat)^(-s.exponent) := by
    have eq := ((normalized_fifthPower_unitJones_iff_seed_traces_signed s w wr).mp unit).2
    have evaluation := evaluate_foldedTracePolynomial (4 : Rat) (by decide) w
    rw [show (4 : Rat)⁻¹ = 1/4 by decide +kernel] at evaluation
    change (reducedBurau 4 (1/4) _ (ofWord (w.map foldCrossing))).trace = _
    rw [← foldedBurauTrace_eq_threeStrand_trace 4 (1/4) (by decide +kernel),← evaluation,
      evaluate_congr 4 (congrFun eq)]
    cases s <;> decide +kernel
  have same := BurauNormalForm.reducedBurau_trace_cyclic (4 : Rat) (1/4) (by decide +kernel) move
  change (atFour (ofWord (w.map foldCrossing))).trace =
    (atFour (fullTwists d * ofWord (List.replicate k c))).trace at same
  rw [exactTrace,power] at same
  have positive : (0 : Rat) < (4 : Rat)^(5*s.exponent) := Rat.zpow_pos (by decide)
  have center : d = s.exponent := by
    rcases Int.lt_trichotomy d s.exponent with hd | hd | hd
    · exact False.elim ((Rat.ne_of_lt (trace_twist_strict _ positive hd)) same.symm)
    · exact hd
    · exact False.elim ((Rat.ne_of_lt (trace_twist_strict _ positive hd)) same)
  rw [BurauNormalForm.writhe_mul,BurauNormalForm.writhe_fullTwists,center,writhe_generator_replicate] at targetWr
  have lengthSign : k = 1 ∧ c.sign = s.flip := by
    cases s <;> cases hc : c.sign <;> simp [hc,Sign.exponent,Sign.flip] at targetWr ⊢ <;> omega
  obtain ⟨rfl,cs⟩ := lengthSign
  obtain ⟨i,sign⟩ := c
  change sign = s.flip at cs
  subst sign
  exact ⟨i,center ▸ move⟩

/-- The folded seed can always be cycled to the same representative,
using the second standard three-strand generator. -/
theorem normalized_fifthPower_seed_folded_canonicalForm
    (s : Sign) (w : BraidWord 3) (wr : writhe w = 5*s.exponent)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    Cyclic (ofWord (w.map foldCrossing)) (fullTwists s.exponent * generator 1 s.flip) := by
  obtain ⟨i,move⟩ := normalized_fifthPower_seed_folded_exact_form s w wr unit
  have cases : i = 0 ∨ i = 1 := by
    apply Classical.byContradiction
    intro no
    have bound := i.isLt
    have z : i.val ≠ 0 := fun h => no (.inl (Fin.ext h))
    have o : i.val ≠ 1 := fun h => no (.inr (Fin.ext h))
    omega
  rcases cases with rfl | rfl
  · exact move.trans (BurauNormalForm.fullTwists_same_sign_generators_cyclic s.exponent s.flip)
  · exact move

end Jones.TL₄
