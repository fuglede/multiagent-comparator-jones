import Init.GrindInstances.Ring.Fin
import Proofs.FourStrandFoldKernelRunMoments

/-!
# Modular specializations of the standard Burau trace

A unit of known finite period gives a Laurent evaluation over a finite
ring. A stored matrix retains the three updated column entries at each
crossing, so evaluation follows the word without expanding its paths.
-/

namespace Jones.TL₄

open Lean.Grind SparseLaurent
attribute [local instance] Lean.Grind.Ring.intCast

private abbrev StoredMatrix (K : Type) := Vector (Vector K 3) 3

private def storedGenerator [CommRing K] (t ti : K) (c : Crossing 3) (m : StoredMatrix K) : StoredMatrix K :=
  m.set c.index.val
    (Vector.ofFn fun j => burauGenerator t ti c (fun i => m[i.val][j.val]) c.index) c.index.isLt

private theorem storedGenerator_get [CommRing K] (t ti : K) (c : Crossing 3) (m : StoredMatrix K)
    (i j : Fin 3) : (storedGenerator t ti c m)[i.val][j.val] =
      burauGenerator t ti c (fun k => m[k.val][j.val]) i := by
  by_cases same : i = c.index
  · subst i
    simp [storedGenerator]
  · have ne : c.index.val ≠ i.val := fun h => same (Fin.eq_of_val_eq h.symm)
    simp [storedGenerator,Vector.getElem_set_ne _ _ ne,burauGenerator,same]

private def storedWord [CommRing K] (t ti : K) : BraidWord 3 → StoredMatrix K
  | [] => Vector.ofFn fun i => Vector.ofFn fun j => supported j 1 i
  | c::w => storedGenerator t ti c (storedWord t ti w)

private theorem storedWord_column [CommRing K] (t ti : K) (w : BraidWord 3) (j : Fin 3) :
    (fun i : Fin 3 => (storedWord t ti w)[i.val][j.val]) = burauWord t ti w (supported j 1) := by
  induction w with
  | nil => funext i; simp [storedWord,burauWord]
  | cons c w ih =>
    funext i
    rw [storedWord,storedGenerator_get,ih,burauWord]

/-- The standard Burau trace evaluated with intermediate matrices stored. -/
def storedBurauTrace [CommRing K] (t ti : K) (w : BraidWord 3) : K :=
  let m := storedWord t ti w
  m[0][0]+m[1][1]+m[2][2]

theorem storedBurauTrace_eq [CommRing K] (t ti : K) (w : BraidWord 3) :
    storedBurauTrace t ti w = standardBurauTrace t ti w := by
  have entry (i : Fin 3) : (storedWord t ti w)[i.val][i.val] = burauWord t ti w (supported i 1) i :=
    congrFun (storedWord_column t ti w i) i
  have h₀ : (storedWord t ti w)[0][0] = burauWord t ti w (supported 0 1) 0 := entry 0
  have h₁ : (storedWord t ti w)[1][1] = burauWord t ti w (supported 1 1) 1 := entry 1
  have h₂ : (storedWord t ti w)[2][2] = burauWord t ti w (supported 2 1) 2 := entry 2
  unfold storedBurauTrace standardBurauTrace
  dsimp only
  rw [h₀,h₁,h₂]

private def periodicWeight [CommRing K] (t : K) (period : Nat) (e : Int) : K :=
  t^((e%(period:Int)).toNat)

private theorem pow_mod_period [CommRing K] (t : K) (period : Nat) (cycle : t^period = 1) (n : Nat) :
    t^(n%period) = t^n := by
  have cancel (k m : Nat) : t^(m+period*k) = t^m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m+period*(k+1)=m+period*k+period by rw [Nat.mul_succ,Nat.add_assoc],Semiring.pow_add,ih,cycle,Semiring.mul_one]
  simpa only [Nat.mod_add_div] using (cancel (n/period) (n%period)).symm

private theorem periodicWeight_add [CommRing K] (t : K) (period : Nat) (pos : 0 < period)
    (cycle : t^period = 1) (a b : Int) : periodicWeight t period (a+b) = periodicWeight t period a*periodicWeight t period b := by
  let pa := (a%(period:Int)).toNat
  let pb := (b%(period:Int)).toNat
  have modNe : (period:Int) ≠ 0 := by omega
  have paCast : (pa:Int) = a%(period:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ modNe)
  have pbCast : (pb:Int) = b%(period:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ modNe)
  have residue : ((a+b)%(period:Int)).toNat = (pa+pb)%period := by
    rw [Int.add_emod,← paCast,← pbCast,← Int.natCast_add,← Int.natCast_emod]
    rfl
  change t^(((a+b)%(period:Int)).toNat) = t^pa*t^pb
  rw [residue,pow_mod_period t period cycle,Semiring.pow_add]

/-- Evaluate the standard Burau trace modulo `n`, at a residue whose
positive period is supplied by the caller. -/
def modularStandardTrace {n : Nat} [NeZero n] (t : Fin n) (period : Nat) (w : BraidWord 3) : Fin n :=
  storedBurauTrace (periodicWeight t period 1) (periodicWeight t period (-1)) w

private theorem modularStandardTrace_eq {n : Nat} [NeZero n] (t : Fin n) (period : Nat) (pos : 0 < period)
    (cycle : t^period = 1) (w : BraidWord 3) :
    modularStandardTrace t period w = weightedEval (periodicWeight t period) (standardTracePolynomial w) := by
  have zero : periodicWeight t period 0 = 1 := by
    simp [periodicWeight,Semiring.pow_zero]
  have one : weightedEval (periodicWeight t period) [(0,1)] = 1 := by
    simp [zero,Ring.intCast_one,Semiring.one_mul,Semiring.add_zero]
  rw [modularStandardTrace,storedBurauTrace_eq]
  exact (evaluate_tracePolynomials_by (weightedEval (periodicWeight t period)) (periodicWeight t period) rfl
    (weightedEval_addShift _ (periodicWeight_add t period pos cycle)) one zero w).1.symm

namespace FoldKernelTransfer

/-- Unit Jones for a normalized fifth power forces the modular standard
trace to equal the specialization of `-u²`. -/
theorem modularStandardTrace_of_squaredRun_unitJones {n : Nat} [NeZero n] (t : Fin n) (period : Nat)
    (pos : 0 < period) (cycle : t^period = 1) (v : BraidWord 3) (runs : List KernelRun)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed runs))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    modularStandardTrace t period (squaredRunsSeed runs) = -(t^(2%period)) := by
  have same := squaredKernel_standardTrace_of_unitJones v (kernelRunLetters runs) factor unit
  have value := weightedEval_congr (periodicWeight t period) (congrFun same)
  rw [modularStandardTrace_eq t period pos cycle]
  apply value.trans
  simp [Ring.intCast_neg,Ring.intCast_one,periodicWeight,Semiring.add_zero]
  grind only

open LaurentCornerMatrix (Matrix mul identity mul_assoc mul_identity identity_mul burauMatrix burauMatrix_append burauMatrix_trace)

private abbrev Residue := Fin 65537

private def residueOuter (x y : Residue) : Matrix Residue := fun i j =>
  if i = 0 then (if j = 0 then x else if j = 1 then (1-x)*21846 else 0)
  else if i = 2 then (if j = 2 then y else if j = 1 then (1-y)*43692 else 0)
  else if j = 1 then 1 else 0

private theorem residueOuter_mul (x y u v : Residue) :
    mul (residueOuter x y) (residueOuter u v) = residueOuter (x*u) (y*v) := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp [residueOuter,mul] <;> grind only

private theorem residueOuter_one : residueOuter 1 1 = identity := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private def firstWeight (s : Sign) : Residue := if s = .positive then 49153 else 4
private def lastWeight (s : Sign) : Residue := if s = .positive then 4 else 49153

private theorem residueFirstSquare (s : Sign) :
    burauMatrix (2 : Residue) 32769 (foldKernelFirstWord s ++ foldKernelFirstWord s) =
      residueOuter (firstWeight s) (lastWeight s) := by
  funext i j
  cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem residueFirstPowers (s : Sign) (n : Nat) :
    burauMatrix (2 : Residue) 32769 ((List.replicate (2*n) (foldKernelFirstWord s)).flatten) =
      residueOuter ((firstWeight s)^n) ((lastWeight s)^n) := by
  induction n with
  | zero =>
    change identity = residueOuter ((firstWeight s)^0) ((lastWeight s)^0)
    rw [Semiring.pow_zero,Semiring.pow_zero,residueOuter_one]
  | succ n ih =>
    rw [show 2*(n+1)=2+2*n by omega,← List.replicate_append_replicate,List.flatten_append,burauMatrix_append,ih]
    rw [show (List.replicate 2 (foldKernelFirstWord s)).flatten = foldKernelFirstWord s ++ foldKernelFirstWord s by simp]
    rw [residueFirstSquare,residueOuter_mul,Semiring.pow_succ,Semiring.pow_succ,
      CommSemiring.mul_comm (firstWeight s),CommSemiring.mul_comm (lastWeight s)]

private def middle (s : Sign) : Matrix Residue := burauMatrix (2 : Residue) 32769 [⟨1,s⟩]

private theorem middle_inv : mul (middle .negative) (middle .positive) = identity := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem middle_leftInv : mul (middle .positive) (middle .negative) = identity := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem residueSecondPowers (s : Sign) (n : Nat) :
    burauMatrix (2 : Residue) 32769 ((List.replicate n (foldKernelSecondWord s)).flatten) =
      mul (mul (middle .positive) (burauMatrix (2 : Residue) 32769 ((List.replicate n (foldKernelFirstWord s)).flatten)))
        (middle .negative) := by
  induction n with
  | zero =>
    change identity = mul (mul (middle .positive) identity) (middle .negative)
    rw [mul_identity,middle_leftInv]
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons,burauMatrix_append,ih,burauMatrix_append]
    rw [show foldKernelSecondWord s = [⟨1,.positive⟩] ++ foldKernelFirstWord s ++ [⟨1,.negative⟩] by rfl]
    simp only [burauMatrix_append,mul_assoc]
    have hp : burauMatrix (2 : Residue) 32769 [⟨1,.positive⟩] = middle .positive := rfl
    have hn : burauMatrix (2 : Residue) 32769 [⟨1,.negative⟩] = middle .negative := rfl
    rw [hp,hn,← mul_assoc (middle .negative) (middle .positive),middle_inv,identity_mul]

private def unpack (m : StoredMatrix Residue) : Matrix Residue := fun i j => m[i.val][j.val]

private theorem unpack_storedGenerator (c : Crossing 3) (m : StoredMatrix Residue) :
    unpack (storedGenerator 2 32769 c m) = mul (burauMatrix (2 : Residue) 32769 [c]) (unpack m) := by
  funext i j
  rw [unpack,storedGenerator_get]
  exact (congrFun (LaurentCornerMatrix.burauMatrix_singleton_apply 2 32769 c (fun k => m[k.val][j.val])) i).symm

private theorem unpack_storedWord (w : BraidWord 3) :
    unpack (storedWord 2 32769 w) = burauMatrix (2 : Residue) 32769 w := by
  induction w with
  | nil => funext i j; simp [storedWord,unpack,burauMatrix,supported,identity]
  | cons c w ih =>
    change unpack (storedGenerator 2 32769 c (storedWord 2 32769 w)) = burauMatrix (2 : Residue) 32769 ([c]++w)
    rw [unpack_storedGenerator,ih,burauMatrix_append]

private def storedOuter (x y : Residue) (m : StoredMatrix Residue) : StoredMatrix Residue :=
  let first : Vector Residue 3 := Vector.ofFn fun j : Fin 3 => x*m[0][j.val]+((1:Residue)-x)*(21846:Residue)*m[1][j.val]
  let last : Vector Residue 3 := Vector.ofFn fun j : Fin 3 => y*m[2][j.val]+((1:Residue)-y)*(43692:Residue)*m[1][j.val]
  #v[first,m[1],last]

private theorem unpack_storedOuter (x y : Residue) (m : StoredMatrix Residue) :
    unpack (storedOuter x y m) = mul (residueOuter x y) (unpack m) := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> simp [unpack,storedOuter,residueOuter,mul] <;> grind only

private def storedSquaredRun (r : KernelRun) (m : StoredMatrix Residue) : StoredMatrix Residue :=
  let first := storedOuter ((firstWeight r.sign)^r.copies) ((lastWeight r.sign)^r.copies)
  if r.second then storedGenerator 2 32769 ⟨1,.positive⟩ (first (storedGenerator 2 32769 ⟨1,.negative⟩ m))
  else first m

private theorem unpack_storedSquaredRun (r : KernelRun) (m : StoredMatrix Residue) :
    unpack (storedSquaredRun r m) =
      mul (burauMatrix (2 : Residue) 32769 ({r with copies := 2*r.copies} : KernelRun).word) (unpack m) := by
  obtain ⟨side,s,n⟩ := r
  cases side
  · change unpack (storedOuter ((firstWeight s)^n) ((lastWeight s)^n) m) =
      mul (burauMatrix (2 : Residue) 32769 ((List.replicate (2*n) (foldKernelFirstWord s)).flatten)) (unpack m)
    rw [unpack_storedOuter,residueFirstPowers]
  · change unpack (storedGenerator 2 32769 ⟨1,.positive⟩
        (storedOuter ((firstWeight s)^n) ((lastWeight s)^n) (storedGenerator 2 32769 ⟨1,.negative⟩ m))) =
      mul (burauMatrix (2 : Residue) 32769 ((List.replicate (2*n) (foldKernelSecondWord s)).flatten)) (unpack m)
    rw [unpack_storedGenerator,unpack_storedOuter,unpack_storedGenerator,residueSecondPowers,residueFirstPowers]
    simp [middle,mul_assoc]

private def storedSquaredRuns (runs : List KernelRun) : StoredMatrix Residue :=
  runs.foldr storedSquaredRun (storedWord 2 32769 (fifthPowerReferenceSeed .positive))

private theorem unpack_storedSquaredRuns (runs : List KernelRun) :
    unpack (storedSquaredRuns runs) = burauMatrix (2 : Residue) 32769 (squaredRunsSeed runs) := by
  induction runs with
  | nil => exact unpack_storedWord _
  | cons r rs ih =>
    rw [squaredRunsSeed_eq_kernelRunsSeed] at ih ⊢
    simp only [kernelRunsSeed,List.map_cons,kernelRunsWord,List.append_assoc] at ih ⊢
    change unpack (storedSquaredRun r (storedSquaredRuns rs)) = _
    rw [unpack_storedSquaredRun,ih]
    simp only [burauMatrix_append]

/-- The standard trace of squared-generator runs at `u = 2` modulo
65537. Each run takes one diagonal action in its eigenbasis. -/
def modularSquaredRunTrace (runs : List KernelRun) : Fin 65537 :=
  LaurentCornerMatrix.trace (unpack (storedSquaredRuns runs))

/-- A unit-Jones normalized fifth power has modular trace `-4`. -/
theorem modularSquaredRunTrace_of_unitJones (v : BraidWord 3) (runs : List KernelRun)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed runs))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    modularSquaredRunTrace runs = 65533 := by
  have checked := modularStandardTrace_of_squaredRun_unitJones (2 : Residue) 32 (by decide) (by decide +kernel) v runs factor unit
  unfold modularSquaredRunTrace
  rw [unpack_storedSquaredRuns,burauMatrix_trace]
  unfold modularStandardTrace at checked
  rw [storedBurauTrace_eq] at checked
  exact checked

private theorem signed_power_periodic (t ti : Residue) (cycle : t^16 = 1)
    (inverseWeight : periodicWeight t 16 (-1) = ti) (s : Sign) (n : Nat) :
    (if s = .positive then t else ti)^n = periodicWeight t 16 (s.exponent*(n:Int)) := by
  cases s
  · change t^n = periodicWeight t 16 (1*(n:Int))
    rw [Int.one_mul]
    unfold periodicWeight
    rw [← Int.natCast_emod,Int.toNat_natCast,pow_mod_period t 16 cycle]
  · change ti^n = periodicWeight t 16 ((-1)*(n:Int))
    rw [Int.neg_one_mul]
    induction n with
    | zero => simp [periodicWeight,Semiring.pow_zero]
    | succ n ih =>
      rw [Semiring.pow_succ,ih,show -((n+1:Nat):Int) = -(n:Int)+(-1) by omega,
        periodicWeight_add t 16 (by decide) cycle,inverseWeight]

private def residueRun (r : KernelRun) : KernelRun :=
  ⟨r.second,.positive,(r.signedCopies%16).toNat⟩

private theorem storedSquaredRun_residue (r : KernelRun) (m : StoredMatrix Residue) :
    storedSquaredRun r m = storedSquaredRun (residueRun r) m := by
  have first : (firstWeight r.sign)^r.copies = (firstWeight .positive)^(residueRun r).copies :=
    signed_power_periodic (49153 : Residue) 4 (by decide +kernel) (by decide +kernel) r.sign r.copies
  have last : (lastWeight r.sign)^r.copies = (lastWeight .positive)^(residueRun r).copies :=
    signed_power_periodic (4 : Residue) 49153 (by decide +kernel) (by decide +kernel) r.sign r.copies
  unfold storedSquaredRun
  rw [first,last]
  rfl

private theorem storedSquaredRuns_residue (runs : List KernelRun) :
    storedSquaredRuns runs = storedSquaredRuns (runs.map residueRun) := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    change storedSquaredRun r (storedSquaredRuns rs) = storedSquaredRun (residueRun r) (storedSquaredRuns (rs.map residueRun))
    rw [ih,storedSquaredRun_residue]

/-- The modular trace depends only on the generator of each run and
its signed square exponent modulo sixteen. -/
theorem modularSquaredRunTrace_congr {runs other : List KernelRun}
    (same : runs.map (fun r => (r.second,r.signedCopies%16)) = other.map (fun r => (r.second,r.signedCopies%16))) :
    modularSquaredRunTrace runs = modularSquaredRunTrace other := by
  have reps : runs.map residueRun = other.map residueRun := by
    have mapped := congrArg (List.map (fun (side,n) => (⟨side,.positive,n.toNat⟩ : KernelRun))) same
    simp only [List.map_map,Function.comp_def] at mapped
    exact mapped
  unfold modularSquaredRunTrace
  rw [storedSquaredRuns_residue runs,storedSquaredRuns_residue other,reps]

end FoldKernelTransfer
end Jones.TL₄
