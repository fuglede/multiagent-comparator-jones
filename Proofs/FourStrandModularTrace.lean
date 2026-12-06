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

private def unpack {K : Type} (m : StoredMatrix K) : Matrix K := fun i j => m[i.val][j.val]

private theorem unpack_storedGenerator [CommRing K] (t ti : K) (c : Crossing 3) (m : StoredMatrix K) :
    unpack (storedGenerator t ti c m) = mul (burauMatrix t ti [c]) (unpack m) := by
  funext i j
  rw [unpack,storedGenerator_get]
  exact (congrFun (LaurentCornerMatrix.burauMatrix_singleton_apply t ti c (fun k => m[k.val][j.val])) i).symm

private theorem unpack_storedWord [CommRing K] (t ti : K) (w : BraidWord 3) :
    unpack (storedWord t ti w) = burauMatrix t ti w := by
  induction w with
  | nil => funext i j; simp [storedWord,unpack,burauMatrix,supported,identity]
  | cons c w ih =>
    change unpack (storedGenerator t ti c (storedWord t ti w)) = burauMatrix t ti ([c]++w)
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
  | nil => exact unpack_storedWord _ _ _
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


private def identity65537 : StoredMatrix Residue := #v[#v[1,0,0],#v[0,1,0],#v[0,0,1]]

private def powers65537First : Vector (StoredMatrix Residue) 16 :=
  #v[#v[#v[1,0,0],#v[0,1,0],#v[0,0,1]],
    #v[#v[49153,49153,0],#v[0,1,0],#v[0,65535,4]],
    #v[#v[61441,45057,0],#v[0,1,0],#v[0,65527,16]],
    #v[#v[64513,44033,0],#v[0,1,0],#v[0,65495,64]],
    #v[#v[65281,43777,0],#v[0,1,0],#v[0,65367,256]],
    #v[#v[65473,43713,0],#v[0,1,0],#v[0,64855,1024]],
    #v[#v[65521,43697,0],#v[0,1,0],#v[0,62807,4096]],
    #v[#v[65533,43693,0],#v[0,1,0],#v[0,54615,16384]],
    #v[#v[65536,43692,0],#v[0,1,0],#v[0,21847,65536]],
    #v[#v[16384,60076,0],#v[0,1,0],#v[0,21849,65533]],
    #v[#v[4096,64172,0],#v[0,1,0],#v[0,21857,65521]],
    #v[#v[1024,65196,0],#v[0,1,0],#v[0,21889,65473]],
    #v[#v[256,65452,0],#v[0,1,0],#v[0,22017,65281]],
    #v[#v[64,65516,0],#v[0,1,0],#v[0,22529,64513]],
    #v[#v[16,65532,0],#v[0,1,0],#v[0,24577,61441]],
    #v[#v[4,65536,0],#v[0,1,0],#v[0,32769,49153]]]

private def powers65537Second : Vector (StoredMatrix Residue) 16 :=
  #v[#v[#v[1,0,0],#v[0,1,0],#v[0,0,1]],
    #v[#v[32769,8192,57345],#v[65534,16386,49155],#v[65535,1,3]],
    #v[#v[40961,10240,55297],#v[16373,20486,45067],#v[65527,5,11]],
    #v[#v[43009,10752,54785],#v[20437,21526,44075],#v[65495,21,43]],
    #v[#v[43521,10880,54657],#v[21333,21846,43947],#v[65367,85,171]],
    #v[#v[43649,10912,54625],#v[21077,22166,44395],#v[64855,341,683]],
    #v[#v[43681,10920,54617],#v[19093,23206,46427],#v[62807,1365,2731]],
    #v[#v[43689,10922,54615],#v[10917,27306,54615],#v[54615,5461,10923]],
    #v[#v[43691,43691,21846],#v[43690,43691,21845],#v[21847,21845,43691]],
    #v[#v[10923,35499,30038],#v[43693,27306,38227],#v[21849,21844,43689]],
    #v[#v[2731,33451,32086],#v[27317,23206,42315],#v[21857,21840,43681]],
    #v[#v[683,32939,32598],#v[23253,22166,43307],#v[21889,21824,43649]],
    #v[#v[171,32811,32726],#v[22357,21846,43435],#v[22017,21760,43521]],
    #v[#v[43,32779,32758],#v[22613,21526,42987],#v[22529,21504,43009]],
    #v[#v[11,32771,32766],#v[24597,20486,40955],#v[24577,20480,40961]],
    #v[#v[3,32769,32768],#v[32773,16386,32767],#v[32769,16384,32769]]]

private def reference65537 : StoredMatrix Residue := #v[#v[65533,2,2],#v[65533,2,65535],#v[0,2,65535]]

private def powers65537 (side : Bool) : Vector (StoredMatrix Residue) 16 :=
  if side then powers65537Second else powers65537First

private theorem powers65537_eq (side : Bool) (n : Fin 16) :
    (powers65537 side)[n.val] = storedSquaredRun ⟨side,.positive,n.val⟩ identity65537 := by
  cases side <;> revert n <;> decide +kernel

private def modularTableProduct {n : Nat} [NeZero n] (a b : StoredMatrix (Fin n)) : StoredMatrix (Fin n) :=
  Vector.ofFn fun i : Fin 3 => Vector.ofFn fun j : Fin 3 =>
    Fin.ofNat n (a[i.val][0].val*b[0][j.val].val + a[i.val][1].val*b[1][j.val].val +
      a[i.val][2].val*b[2][j.val].val)

private theorem modularTableProduct_eq {n : Nat} [NeZero n] (a b : StoredMatrix (Fin n)) :
    unpack (modularTableProduct a b) = mul (unpack a) (unpack b) := by
  funext i j
  apply Fin.ext
  simp only [modularTableProduct,unpack,mul,Vector.getElem_ofFn,Fin.ofNat,Fin.val_mul,Fin.val_add]
  simp [Nat.mod_add_mod,Nat.add_mod_mod]

private def tableRun65537 (r : KernelRun) (m : StoredMatrix Residue) : StoredMatrix Residue :=
  let n := Fin.ofNat 16 (r.signedCopies%16).toNat
  modularTableProduct (powers65537 r.second)[n.val] m

private theorem tableRun65537_eq (r : KernelRun) (m : StoredMatrix Residue) :
    unpack (tableRun65537 r m) = unpack (storedSquaredRun r m) := by
  have unpackIdentity : unpack identity65537 = identity := by
    funext i j
    rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> rfl
  have range : (r.signedCopies%16).toNat < 16 := by omega
  unfold tableRun65537
  rw [modularTableProduct_eq,powers65537_eq]
  simp only [Fin.ofNat,Nat.mod_eq_of_lt range]
  change mul (unpack (storedSquaredRun (residueRun r) identity65537)) (unpack m) = _
  rw [← storedSquaredRun_residue r identity65537, unpack_storedSquaredRun,
    unpackIdentity, mul_identity, unpack_storedSquaredRun]

/-- The trace modulo 65537 using one stored power per squared run. -/
def modularSquaredRunTraceTable65537 (runs : List KernelRun) : Fin 65537 :=
  LaurentCornerMatrix.trace (unpack (runs.foldr tableRun65537 reference65537))

/-- Stored powers compute the same modular trace as the run transfer. -/
theorem modularSquaredRunTraceTable65537_eq (runs : List KernelRun) :
    modularSquaredRunTraceTable65537 runs = modularSquaredRunTrace runs := by
  have same (rs : List KernelRun) : rs.foldr tableRun65537 reference65537 = storedSquaredRuns rs := by
    induction rs with
    | nil => decide +kernel
    | cons r rs ih =>
      change tableRun65537 r (rs.foldr tableRun65537 reference65537) = storedSquaredRun r (storedSquaredRuns rs)
      rw [ih]
      have eq := tableRun65537_eq r (storedSquaredRuns rs)
      apply Vector.ext; intro i hi
      apply Vector.ext; intro j hj
      exact congrFun (congrFun eq ⟨i,hi⟩) ⟨j,hj⟩
  simp only [modularSquaredRunTraceTable65537,modularSquaredRunTrace,same]

private abbrev SmallResidue := Fin 17

private def smallMatrix := burauMatrix (2 : SmallResidue) 9

private def smallRun (side : Bool) (s : Sign) (n : Nat) : BraidWord 3 :=
  (⟨side,s,2*n⟩ : KernelRun).word

private theorem smallRun_append (side : Bool) (s : Sign) (a b : Nat) :
    smallRun side s (a+b) = smallRun side s a ++ smallRun side s b := by
  cases side <;> simp only [smallRun,KernelRun.word,
    Nat.mul_add,← List.replicate_append_replicate,List.flatten_append]

private theorem smallRun_cycle (side : Bool) (s : Sign) : smallMatrix (smallRun side s 4) = identity := by
  funext i j
  change (smallMatrix (smallRun side s 4)) i j = _
  rw [smallMatrix,← unpack_storedWord]
  cases side <;> cases s <;> revert i j <;> decide +kernel

private theorem smallRun_period_of_matrix_cycle [CommRing K] (t ti : K) (side : Bool) (s : Sign)
    (cycle : burauMatrix t ti (smallRun side s 4) = identity) (n : Nat) :
    burauMatrix t ti (smallRun side s (n%4)) = burauMatrix t ti (smallRun side s n) := by
  have cancel (k m : Nat) : burauMatrix t ti (smallRun side s (m+4*k)) =
      burauMatrix t ti (smallRun side s m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m+4*(k+1)=m+4*k+4 by omega,smallRun_append]
      have append : burauMatrix t ti (smallRun side s (m+4*k) ++ smallRun side s 4) =
          mul (burauMatrix t ti (smallRun side s (m+4*k))) (burauMatrix t ti (smallRun side s 4)) :=
        burauMatrix_append _ _ _ _
      rw [append,ih,cycle,mul_identity]
  simpa only [Nat.mod_add_div] using (cancel (n/4) (n%4)).symm

private theorem smallRun_period (side : Bool) (s : Sign) (n : Nat) :
    smallMatrix (smallRun side s (n%4)) = smallMatrix (smallRun side s n) :=
  smallRun_period_of_matrix_cycle (2 : SmallResidue) 9 side s (smallRun_cycle side s) n

private def smallIdentity : StoredMatrix SmallResidue := #v[#v[1,0,0],#v[0,1,0],#v[0,0,1]]

private def smallPowers (side : Bool) : Vector (StoredMatrix SmallResidue) 4 :=
  if side then
    #v[smallIdentity,#v[#v[9,2,15],#v[14,6,15],#v[15,1,3]],
      #v[#v[11,11,6],#v[10,11,5],#v[7,5,11]],#v[#v[3,9,8],#v[13,6,7],#v[9,4,9]]]
  else
    #v[smallIdentity,#v[#v[13,13,0],#v[0,1,0],#v[0,15,4]],
      #v[#v[16,12,0],#v[0,1,0],#v[0,7,16]],#v[#v[4,16,0],#v[0,1,0],#v[0,9,13]]]

private def smallReference : StoredMatrix SmallResidue := #v[#v[13,2,2],#v[13,2,15],#v[0,2,15]]

private def smallRunEntry (side : Bool) (s : Sign) (n : Fin 4) : StoredMatrix SmallResidue :=
  let i := if s = .positive then n else -n
  (smallPowers side)[i.val]

private theorem smallRunEntry_eq (side : Bool) (s : Sign) (n : Fin 4) :
    unpack (smallRunEntry side s n) = smallMatrix (smallRun side s n.val) := by
  funext i j
  rw [smallMatrix,← unpack_storedWord]
  cases side <;> cases s <;> revert n i j <;> decide +kernel

private def smallProduct (a b : StoredMatrix SmallResidue) : StoredMatrix SmallResidue :=
  Vector.ofFn fun i : Fin 3 => Vector.ofFn fun j : Fin 3 =>
    Fin.ofNat 17 (a[i.val][0].val*b[0][j.val].val + a[i.val][1].val*b[1][j.val].val +
      a[i.val][2].val*b[2][j.val].val)

private theorem smallProduct_eq (a b : StoredMatrix SmallResidue) :
    unpack (smallProduct a b) = mul (unpack a) (unpack b) := by
  funext i j
  apply Fin.ext
  simp only [smallProduct,unpack,mul,Vector.getElem_ofFn,Fin.ofNat,Fin.val_mul,Fin.val_add]
  simp [Nat.mod_add_mod,Nat.add_mod_mod]

private def smallRunProduct (r : KernelRun) (m : StoredMatrix SmallResidue) : StoredMatrix SmallResidue :=
  smallProduct (smallRunEntry r.second r.sign (Fin.ofNat 4 r.copies)) m

private theorem smallRunProduct_eq (r : KernelRun) (m : StoredMatrix SmallResidue) :
    unpack (smallRunProduct r m) = mul (smallMatrix ({r with copies := 2*r.copies} : KernelRun).word) (unpack m) := by
  rw [smallRunProduct,smallProduct_eq,smallRunEntry_eq]
  exact congrArg (fun a => mul a (unpack m)) (smallRun_period r.second r.sign r.copies)

private theorem smallProducts_eq (runs : List KernelRun) :
    unpack (runs.foldr smallRunProduct smallReference) = smallMatrix (squaredRunsSeed runs) := by
  induction runs with
  | nil =>
    funext i j
    rw [smallMatrix,← unpack_storedWord]
    revert i j
    decide +kernel
  | cons r rs ih =>
    rw [squaredRunsSeed_eq_kernelRunsSeed] at ih ⊢
    simp only [kernelRunsSeed,List.map_cons,kernelRunsWord,List.append_assoc,List.foldr_cons] at ih ⊢
    rw [smallRunProduct_eq,ih]
    simp only [smallMatrix,burauMatrix_append]

/-- The trace at `u=2` modulo seventeen. Each signed square exponent is
reduced modulo four before multiplying the corresponding matrix. -/
def modularSquaredRunTrace17 (runs : List KernelRun) : Fin 17 :=
  LaurentCornerMatrix.trace (unpack (runs.foldr smallRunProduct smallReference))

/-- Unit Jones forces the trace at `u=2` modulo seventeen to equal `-4`. -/
theorem modularSquaredRunTrace17_of_unitJones (v : BraidWord 3) (runs : List KernelRun)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed runs))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    modularSquaredRunTrace17 runs = 13 := by
  have checked := modularStandardTrace_of_squaredRun_unitJones (2 : SmallResidue) 8 (by decide) (by decide +kernel) v runs factor unit
  unfold modularSquaredRunTrace17
  rw [smallProducts_eq,smallMatrix,burauMatrix_trace]
  unfold modularStandardTrace at checked
  rw [storedBurauTrace_eq] at checked
  exact checked

private theorem smallRunIndex_eq (s : Sign) (n : Nat) :
    ((if s=.positive then Fin.ofNat 4 n else -Fin.ofNat 4 n) : Fin 4).val = (s.exponent*(n:Int)%4).toNat := by
  cases s
  · change n%4 = (1*(n:Int)%4).toNat
    omega
  · change (4-n%4)%4 = ((-1)*(n:Int)%4).toNat
    omega

private abbrev Residue257 := Fin 257

private def powers257 (side : Bool) : Vector (StoredMatrix Residue257) 4 :=
  if side then
    #v[#v[#v[1,0,0],#v[0,1,0],#v[0,0,1]],
      #v[#v[193,12,245],#v[242,52,221],#v[245,3,13]],
      #v[#v[205,77,180],#v[98,103,153],#v[53,51,205]],
      #v[#v[13,65,192],#v[113,52,189],#v[65,48,193]]]
  else
    #v[#v[#v[1,0,0],#v[0,1,0],#v[0,0,1]],
      #v[#v[241,209,0],#v[0,1,0],#v[0,245,16]],
      #v[#v[256,206,0],#v[0,1,0],#v[0,53,256]],
      #v[#v[16,254,0],#v[0,1,0],#v[0,65,241]]]

private def reference257 : StoredMatrix Residue257 := #v[#v[241,4,12],#v[241,4,253],#v[0,4,253]]

private theorem runCycle257 (side : Bool) (s : Sign) :
    burauMatrix (4 : Residue257) 193 (smallRun side s 4) = identity := by
  funext i j
  change (burauMatrix (4 : Residue257) 193 (smallRun side s 4)) i j = _
  rw [← unpack_storedWord]
  cases side <;> cases s <;> revert i j <;> decide +kernel

private theorem powers257_eq (side : Bool) (s : Sign) (n : Fin 4) :
    unpack (powers257 side)[(if s = .positive then n else -n).val] =
      burauMatrix (4 : Residue257) 193 (smallRun side s n.val) := by
  funext i j
  rw [← unpack_storedWord]
  cases side <;> cases s <;> revert n i j <;> decide +kernel

private def runResidue257 (r : KernelRun) : Bool × Int := (r.second,r.signedCopies % 4)

private def tableStep257 (r : Bool × Int) (m : StoredMatrix Residue257) : StoredMatrix Residue257 :=
  modularTableProduct (powers257 r.1)[(Fin.ofNat 4 r.2.toNat).val] m

private theorem tableStep257_eq (r : KernelRun) (m : StoredMatrix Residue257) :
    unpack (tableStep257 (runResidue257 r) m) = mul
      (burauMatrix (4 : Residue257) 193 ({r with copies := 2*r.copies} : KernelRun).word) (unpack m) := by
  have range : (r.signedCopies%4).toNat < 4 := by omega
  have index := smallRunIndex_eq r.sign r.copies
  change (if r.sign=.positive then Fin.ofNat 4 r.copies else -Fin.ofNat 4 r.copies).val =
    (r.signedCopies%4).toNat at index
  have finIndex : Fin.ofNat 4 (r.signedCopies%4).toNat =
      (if r.sign=.positive then Fin.ofNat 4 r.copies else -Fin.ofNat 4 r.copies) := by
    apply Fin.ext
    change (r.signedCopies%4).toNat % 4 = _
    rw [Nat.mod_eq_of_lt range,index]
  unfold tableStep257
  rw [modularTableProduct_eq]
  change mul (unpack (powers257 r.second)[(Fin.ofNat 4 (r.signedCopies%4).toNat).val]) (unpack m) = _
  have entry := congrArg (fun n : Fin 4 => (powers257 r.second)[n.val]) finIndex
  rw [entry,powers257_eq]
  exact congrArg (fun a => mul a (unpack m))
    (smallRun_period_of_matrix_cycle (4 : Residue257) 193 r.second r.sign (runCycle257 r.second r.sign) r.copies)

private theorem tableRuns257_eq (runs : List KernelRun) :
    unpack ((runs.map runResidue257).foldr tableStep257 reference257) =
      burauMatrix (4 : Residue257) 193 (squaredRunsSeed runs) := by
  induction runs with
  | nil =>
    funext i j
    rw [← unpack_storedWord]
    revert i j
    decide +kernel
  | cons r rs ih =>
    rw [squaredRunsSeed_eq_kernelRunsSeed] at ih ⊢
    simp only [kernelRunsSeed,List.map_cons,kernelRunsWord,List.append_assoc,List.foldr_cons] at ih ⊢
    rw [tableStep257_eq,ih]
    simp only [burauMatrix_append]

/-- The trace at `u=4` modulo 257. The squared runs have period four. -/
def modularSquaredRunTrace257 (runs : List KernelRun) : Fin 257 :=
  LaurentCornerMatrix.trace (unpack ((runs.map runResidue257).foldr tableStep257 reference257))

/-- Unit Jones forces the trace at `u=4` modulo 257 to equal `-16`. -/
theorem modularSquaredRunTrace257_of_unitJones (v : BraidWord 3) (runs : List KernelRun)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed runs))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    modularSquaredRunTrace257 runs = 241 := by
  have checked := modularStandardTrace_of_squaredRun_unitJones (4 : Residue257) 8
    (by decide) (by decide +kernel) v runs factor unit
  rw [modularSquaredRunTrace257,tableRuns257_eq,burauMatrix_trace]
  unfold modularStandardTrace at checked
  rw [storedBurauTrace_eq] at checked
  exact checked

/-- The trace modulo 257 depends only on the generator and exponent residue. -/
theorem modularSquaredRunTrace257_congr {runs other : List KernelRun}
    (same : runs.map (fun r => (r.second,r.signedCopies%4)) = other.map (fun r => (r.second,r.signedCopies%4))) :
    modularSquaredRunTrace257 runs = modularSquaredRunTrace257 other := by
  unfold modularSquaredRunTrace257
  change runs.map runResidue257 = other.map runResidue257 at same
  rw [same]

private theorem smallRunProduct_residue (r : KernelRun) :
    smallRunProduct r = fun m => smallProduct
      ((smallPowers r.second)[(r.signedCopies%4).toNat]'(by omega)) m := by
  funext m
  unfold smallRunProduct smallRunEntry
  have index := smallRunIndex_eq r.sign r.copies
  change (smallProduct ((smallPowers r.second)[(if r.sign=.positive then Fin.ofNat 4 r.copies else -Fin.ofNat 4 r.copies).val]) m) = _
  simp only [KernelRun.signedCopies,index]

/-- The trace modulo seventeen depends only on the generator and its
signed square exponent modulo four at each run. -/
theorem modularSquaredRunTrace17_congr {runs other : List KernelRun}
    (same : runs.map (fun r => (r.second,r.signedCopies%4)) = other.map (fun r => (r.second,r.signedCopies%4))) :
    modularSquaredRunTrace17 runs = modularSquaredRunTrace17 other := by
  let step (pair : Bool × Int) (m : StoredMatrix SmallResidue) :=
    smallProduct (smallPowers pair.1)[(Fin.ofNat 4 pair.2.toNat).val] m
  have folder (words : List KernelRun) : words.foldr smallRunProduct smallReference =
      (words.map (fun r => (r.second,r.signedCopies%4))).foldr step smallReference := by
    induction words with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldr_cons,List.map_cons]
      rw [← ih]
      simp only [smallRunProduct_residue,step,Fin.ofNat]
      have bound : (r.signedCopies%4).toNat < 4 := by omega
      simp only [Nat.mod_eq_of_lt bound]
  unfold modularSquaredRunTrace17
  rw [folder,folder,same]

-- Store each matrix as three base-seventeen rows. The prefix contains three
-- runs. The suffix contains four runs and the reference.
private abbrev PackedSmallMatrix := Nat × Nat × Nat

private def packSmallRow (r : Vector SmallResidue 3) : Nat := r[0].val+17*r[1].val+289*r[2].val

private def packSmallMatrix (m : StoredMatrix SmallResidue) : PackedSmallMatrix :=
  (packSmallRow m[0],packSmallRow m[1],packSmallRow m[2])

private def decodeSmallRow (n : Nat) : Vector SmallResidue 3 :=
  #v[Fin.ofNat 17 n,Fin.ofNat 17 (n/17),Fin.ofNat 17 (n/289)]

private def decodeSmallMatrix (m : PackedSmallMatrix) : StoredMatrix SmallResidue :=
  #v[decodeSmallRow m.1,decodeSmallRow m.2.1,decodeSmallRow m.2.2]

private def leftSmallProduct (a b c : Fin 4) : StoredMatrix SmallResidue :=
  smallProduct (smallPowers false)[a.val] (smallProduct (smallPowers true)[b.val] (smallPowers false)[c.val])

private def rightSmallProduct (a b c d : Fin 4) : StoredMatrix SmallResidue :=
  smallProduct (smallPowers true)[a.val] (smallProduct (smallPowers false)[b.val]
    (smallProduct (smallPowers true)[c.val] (smallProduct (smallPowers false)[d.val] smallReference)))

private def leftSmallData (n : Nat) : PackedSmallMatrix :=
  packSmallMatrix (leftSmallProduct (Fin.ofNat 4 (n/16)) (Fin.ofNat 4 (n/4)) (Fin.ofNat 4 n))

private def rightSmallData (n : Nat) : PackedSmallMatrix :=
  packSmallMatrix (rightSmallProduct (Fin.ofNat 4 (n/64)) (Fin.ofNat 4 (n/16)) (Fin.ofNat 4 (n/4)) (Fin.ofNat 4 n))

private def leftSmallTable : Vector PackedSmallMatrix 64 := #v[
  (1, 17, 289), (234, 17, 1411), (220, 17, 4743), (276, 17, 3910),
  (4378, 4451, 899), (2684, 2698, 3527), (773, 700, 4303), (2467, 2453, 1675),
  (1932, 1642, 3271), (2132, 1082, 2998), (3440, 3696, 1965), (2951, 4256, 2238),
  (2468, 2138, 2678), (4595, 3331, 610), (2887, 3013, 2405), (760, 1820, 4473),
  (234, 17, 1411), (220, 17, 4743), (276, 17, 3910), (1, 17, 289),
  (4668, 4451, 4792), (4023, 2698, 3799), (517, 700, 495), (1162, 2453, 1199),
  (2262, 1642, 263), (3413, 1082, 2), (3025, 3696, 162), (1874, 4256, 134),
  (2452, 2138, 1523), (4506, 3331, 963), (2784, 3013, 3577), (730, 1820, 4137),
  (220, 17, 4743), (276, 17, 3910), (1, 17, 289), (234, 17, 1411),
  (3508, 4451, 134), (4141, 2698, 263), (1541, 700, 2), (908, 2453, 162),
  (908, 1642, 2103), (3508, 1082, 3352), (4141, 3696, 3065), (1541, 4256, 1816),
  (2516, 2138, 1816), (4556, 3331, 2103), (2601, 3013, 3352), (850, 1820, 3065),
  (276, 17, 3910), (1, 17, 289), (234, 17, 1411), (220, 17, 4743),
  (3218, 4451, 1443), (3091, 2698, 4904), (1797, 700, 3810), (2213, 2453, 349),
  (850, 1642, 487), (2516, 1082, 1435), (4556, 3696, 4868), (2601, 4256, 3920),
  (2549, 2138, 2971), (4356, 3331, 1750), (2704, 3013, 2180), (608, 1820, 3401)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
private def rightSmallTable : Vector PackedSmallMatrix 256 := #v[
  (625, 4382, 4369), (32, 4382, 3833), (2404, 4382, 1655), (2997, 4382, 2208),
  (313, 906, 1517), (1250, 3774, 1078), (2168, 1575, 4233), (1231, 3620, 4689),
  (1544, 1463, 4831), (1563, 2628, 4219), (3401, 4561, 4753), (3399, 3413, 452),
  (1839, 26, 2787), (328, 3219, 2061), (3654, 2455, 2175), (252, 4175, 2884),
  (32, 4382, 3833), (2404, 4382, 1655), (2997, 4382, 2208), (625, 4382, 4369),
  (377, 906, 4256), (185, 3774, 1082), (1008, 1575, 3701), (1217, 3620, 1962),
  (3357, 1463, 1081), (3585, 2628, 1233), (4600, 4561, 47), (4083, 3413, 4808),
  (2995, 26, 658), (891, 3219, 1806), (1676, 2455, 3756), (3491, 4175, 2591),
  (2404, 4382, 1655), (2997, 4382, 2208), (625, 4382, 4369), (32, 4382, 3833),
  (393, 906, 4808), (4751, 3774, 1081), (718, 1575, 1233), (1290, 3620, 47),
  (1290, 1463, 786), (393, 2628, 4589), (4751, 4561, 1436), (718, 3413, 2563),
  (3284, 26, 2563), (3569, 3219, 786), (4641, 2455, 4589), (4373, 4175, 1436),
  (2997, 4382, 2208), (625, 4382, 4369), (32, 4382, 3833), (2404, 4382, 1655),
  (329, 906, 2069), (903, 3774, 1077), (1878, 1575, 1782), (1304, 3620, 3046),
  (4373, 1463, 4553), (3284, 2628, 2373), (3569, 4561, 940), (4641, 3413, 3120),
  (2128, 26, 4386), (3006, 3219, 1041), (1995, 2455, 3008), (1134, 4175, 1729),
  (313, 906, 1517), (1250, 3774, 1078), (2168, 1575, 4233), (1231, 3620, 4689),
  (1544, 1463, 4831), (1563, 2628, 4219), (3401, 4561, 4753), (3399, 3413, 452),
  (1839, 26, 2787), (328, 3219, 2061), (3654, 2455, 2175), (252, 4175, 2884),
  (625, 4382, 4369), (32, 4382, 3833), (2404, 4382, 1655), (2997, 4382, 2208),
  (1250, 3774, 1078), (2168, 1575, 4233), (1231, 3620, 4689), (313, 906, 1517),
  (1300, 1284, 2788), (878, 1208, 1448), (3919, 4209, 513), (4052, 4268, 1564),
  (292, 2376, 2616), (4863, 3142, 4070), (3542, 3391, 687), (4173, 2625, 4146),
  (531, 242, 889), (968, 3203, 1942), (1143, 2802, 222), (434, 4465, 4082),
  (2168, 1575, 4233), (1231, 3620, 4689), (313, 906, 1517), (1250, 3774, 1078),
  (68, 149, 4395), (3299, 2234, 2139), (1043, 4796, 3821), (2725, 2711, 1164),
  (2441, 4254, 969), (4239, 1348, 530), (3874, 143, 3702), (2059, 3049, 4141),
  (4524, 767, 824), (2171, 2734, 3080), (3433, 1166, 1398), (584, 4129, 3766),
  (1231, 3620, 4689), (313, 906, 1517), (1250, 3774, 1078), (2168, 1575, 4233),
  (312, 328, 1525), (3984, 3654, 4910), (542, 252, 3420), (1783, 1839, 35),
  (3988, 1904, 1140), (4906, 1731, 3434), (3969, 4120, 260), (3051, 4599, 2879),
  (4907, 283, 4304), (1235, 3896, 58), (4677, 3035, 2831), (3436, 4318, 1875),
  (1544, 1463, 4831), (1563, 2628, 4219), (3401, 4561, 4753), (3399, 3413, 452),
  (1839, 26, 2787), (328, 3219, 2061), (3654, 2455, 2175), (252, 4175, 2884),
  (625, 4382, 4369), (32, 4382, 3833), (2404, 4382, 1655), (2997, 4382, 2208),
  (313, 906, 1517), (1250, 3774, 1078), (2168, 1575, 4233), (1231, 3620, 4689),
  (1563, 2628, 4219), (3401, 4561, 4753), (3399, 3413, 452), (1544, 1463, 4831),
  (2827, 3413, 1863), (2424, 1463, 3813), (2118, 2628, 2534), (2521, 4561, 295),
  (2131, 2912, 4676), (278, 407, 985), (2266, 2855, 2975), (4119, 447, 1770),
  (1139, 2416, 2136), (983, 3199, 1908), (3258, 3334, 893), (3431, 2551, 1410),
  (3401, 4561, 4753), (3399, 3413, 452), (1544, 1463, 4831), (1563, 2628, 4219),
  (1368, 1386, 3338), (4177, 3564, 2019), (4673, 3011, 4619), (1864, 833, 1025),
  (2733, 963, 2296), (3900, 4137, 3997), (2486, 1518, 2923), (1319, 3257, 1222),
  (4766, 4138, 3711), (3122, 3986, 2447), (4270, 259, 3424), (1018, 411, 4416),
  (3399, 3413, 452), (1544, 1463, 4831), (1563, 2628, 4219), (3401, 4561, 4753),
  (380, 2912, 4262), (2081, 407, 267), (1279, 2855, 4243), (4491, 447, 3325),
  (1210, 2416, 1989), (3943, 3199, 1949), (2624, 3334, 1586), (197, 2551, 1643),
  (4229, 2628, 3109), (3389, 4561, 1600), (2891, 3413, 1579), (4020, 1463, 3071),
  (1839, 26, 2787), (328, 3219, 2061), (3654, 2455, 2175), (252, 4175, 2884),
  (625, 4382, 4369), (32, 4382, 3833), (2404, 4382, 1655), (2997, 4382, 2208),
  (313, 906, 1517), (1250, 3774, 1078), (2168, 1575, 4233), (1231, 3620, 4689),
  (1544, 1463, 4831), (1563, 2628, 4219), (3401, 4561, 4753), (3399, 3413, 452),
  (328, 3219, 2061), (3654, 2455, 2175), (252, 4175, 2884), (1839, 26, 2787),
  (1904, 3035, 3331), (1731, 4318, 3447), (4120, 283, 809), (4599, 3896, 693),
  (283, 2305, 3158), (3896, 182, 3044), (3035, 4025, 2335), (4318, 946, 2432),
  (3620, 2489, 1888), (906, 3215, 1772), (3774, 3004, 4410), (1575, 2261, 4526),
  (3654, 2455, 2175), (252, 4175, 2884), (1839, 26, 2787), (328, 3219, 2061),
  (1693, 2143, 3751), (699, 480, 672), (4348, 4703, 1742), (412, 1453, 4821),
  (1565, 3374, 1824), (54, 793, 3143), (3380, 1023, 657), (4891, 3604, 4540),
  (3526, 3686, 537), (4520, 4471, 136), (582, 1259, 1685), (4807, 474, 1797),
  (252, 4175, 2884), (1839, 26, 2787), (328, 3219, 2061), (3654, 2455, 2175),
  (397, 3490, 4806), (4202, 816, 1347), (2632, 4178, 2877), (4012, 2211, 1423),
  (1901, 2264, 489), (2321, 4402, 871), (2513, 3486, 2555), (1787, 1365, 1884),
  (1450, 2660, 3191), (247, 3884, 2600), (209, 2833, 1739), (1701, 1609, 2619)]

private theorem decodeSmallRow_pack (r : Vector SmallResidue 3) : decodeSmallRow (packSmallRow r) = r := by
  apply Vector.ext
  intro i hi
  have range : i=0 ∨ i=1 ∨ i=2 := by omega
  have r₀ := r[0].isLt
  have r₁ := r[1].isLt
  have r₂ := r[2].isLt
  rcases range with rfl | rfl | rfl <;> apply Fin.ext
  · change (r[0].val+17*r[1].val+289*r[2].val)%17 = r[0].val
    omega
  · change ((r[0].val+17*r[1].val+289*r[2].val)/17)%17 = r[1].val
    omega
  · change ((r[0].val+17*r[1].val+289*r[2].val)/289)%17 = r[2].val
    omega

private theorem decodeSmallMatrix_pack (m : StoredMatrix SmallResidue) :
    decodeSmallMatrix (packSmallMatrix m) = m := by
  apply Vector.ext
  intro i hi
  have range : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases range with rfl | rfl | rfl <;> exact decodeSmallRow_pack _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
private theorem leftSmallTable_eq : ∀ i : Fin 64, leftSmallTable[i.val] = leftSmallData i.val := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
private theorem rightSmallTable_eq : ∀ i : Fin 256, rightSmallTable[i.val] = rightSmallData i.val := by decide +kernel

private def leftSmallIndex (a b c : Fin 4) : Fin 64 := ⟨16*a.val+4*b.val+c.val,by omega⟩

private def rightSmallIndex (a b c d : Fin 4) : Fin 256 := ⟨64*a.val+16*b.val+4*c.val+d.val,by omega⟩

private def leftSmallLookup (a b c : Fin 4) : StoredMatrix SmallResidue :=
  decodeSmallMatrix (leftSmallTable[(leftSmallIndex a b c).val])

private def rightSmallLookup (a b c d : Fin 4) : StoredMatrix SmallResidue :=
  decodeSmallMatrix (rightSmallTable[(rightSmallIndex a b c d).val])

private theorem leftSmallLookup_eq (a b c : Fin 4) : leftSmallLookup a b c = leftSmallProduct a b c := by
  unfold leftSmallLookup
  rw [leftSmallTable_eq,leftSmallData,decodeSmallMatrix_pack]
  congr 1 <;> apply Fin.ext <;> change _ % 4 = _ <;> simp only [leftSmallIndex] <;> omega

private theorem rightSmallLookup_eq (a b c d : Fin 4) : rightSmallLookup a b c d = rightSmallProduct a b c d := by
  unfold rightSmallLookup
  rw [rightSmallTable_eq,rightSmallData,decodeSmallMatrix_pack]
  congr 1 <;> apply Fin.ext <;> change _ % 4 = _ <;> simp only [rightSmallIndex] <;> omega

private def smallTraceProduct (a b : StoredMatrix SmallResidue) : SmallResidue :=
  let dot (i : Fin 3) := a[i.val][0].val*b[0][i.val].val +
    a[i.val][1].val*b[1][i.val].val + a[i.val][2].val*b[2][i.val].val
  Fin.ofNat 17 (dot 0+dot 1+dot 2)

private theorem smallTraceProduct_eq (a b : StoredMatrix SmallResidue) :
    smallTraceProduct a b = LaurentCornerMatrix.trace (mul (unpack a) (unpack b)) := by
  apply Fin.ext
  simp only [smallTraceProduct,LaurentCornerMatrix.trace,mul,unpack,Fin.ofNat,Fin.val_mul,Fin.val_add]
  simp [Nat.mod_add_mod,Nat.add_mod_mod]

private def smallIndex (n : Int) : Fin 4 := Fin.ofNat 4 (n%4).toNat

private theorem smallRunProduct_index (r : KernelRun) :
    smallRunProduct r = fun m => smallProduct ((smallPowers r.second)[(smallIndex r.signedCopies).val]) m := by
  rw [smallRunProduct_residue]
  have bound : (r.signedCopies%4).toNat < 4 := by omega
  simp only [smallIndex,Fin.ofNat,Nat.mod_eq_of_lt bound]

/-- Evaluate the first-to-first seven-run trace at `u=2` modulo seventeen.
Two tabulated products reduce the trace to a single dot product. -/
def modularForwardSevenTrace17 (a b c d e f g : Int) : Fin 17 :=
  smallTraceProduct (leftSmallLookup (smallIndex a) (smallIndex b) (smallIndex c))
    (rightSmallLookup (smallIndex d) (smallIndex e) (smallIndex f) (smallIndex g))

private def packedSmallDot (row x y z : Nat) : Nat :=
  (row%17)*(x%17) + ((row/17)%17)*(y%17) + ((row/289)%17)*(z%17)

private def packedSmallTraceProduct (a b : PackedSmallMatrix) : SmallResidue :=
  match a, b with
  | (a₀,a₁,a₂), (b₀,b₁,b₂) =>
    Fin.ofNat 17 (packedSmallDot a₀ b₀ b₁ b₂ +
      packedSmallDot a₁ (b₀/17) (b₁/17) (b₂/17) +
      packedSmallDot a₂ (b₀/289) (b₁/289) (b₂/289))

private theorem packedSmallTraceProduct_eq (a b : PackedSmallMatrix) :
    packedSmallTraceProduct a b = smallTraceProduct (decodeSmallMatrix a) (decodeSmallMatrix b) := by
  obtain ⟨a₀,a₁,a₂⟩ := a
  obtain ⟨b₀,b₁,b₂⟩ := b
  rfl

/-- The seven-run trace modulo seventeen, contracted directly from the
packed row entries. -/
def modularForwardSevenTrace17Packed (a b c d e f g : Int) : Fin 17 :=
  packedSmallTraceProduct
    leftSmallTable[(leftSmallIndex (smallIndex a) (smallIndex b) (smallIndex c)).val]
    rightSmallTable[(rightSmallIndex (smallIndex d) (smallIndex e) (smallIndex f) (smallIndex g)).val]

/-- Direct contraction of the packed rows computes the same trace. -/
theorem modularForwardSevenTrace17Packed_eq (a b c d e f g : Int) :
    modularForwardSevenTrace17Packed a b c d e f g = modularForwardSevenTrace17 a b c d e f g := by
  exact packedSmallTraceProduct_eq _ _

theorem modularForwardSevenTrace17_eq (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false) :
    modularForwardSevenTrace17 a.signedCopies b.signedCopies c.signedCopies d.signedCopies
      e.signedCopies f.signedCopies g.signedCopies = modularSquaredRunTrace17 [a,b,c,d,e,f,g] := by
  simp only [modularForwardSevenTrace17,modularSquaredRunTrace17,leftSmallLookup_eq,rightSmallLookup_eq,
    smallTraceProduct_eq,leftSmallProduct,rightSmallProduct,List.foldr_cons,List.foldr_nil,ha,hb,hc,hd,he,hf,hg,
    smallRunProduct_index,smallProduct_eq,mul_assoc]


end FoldKernelTransfer
end Jones.TL₄
