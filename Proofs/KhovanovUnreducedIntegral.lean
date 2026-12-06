import Proofs.KhovanovUnreducedCorrection
import Proofs.KhovanovUnreducedRaising
import Proofs.KhovanovBasepointSaddle
import Proofs.KhovanovReduction

/-! The integer signed differential and its coefficientwise reduction to
the executable unreduced complex over F₂. -/

namespace Jones.Khovanov.UnreducedCube

open Pivot Linearization
open BasepointSaddle (sum_add_map mul_sum_map sum_map_mul)

variable {n : Nat} {word : BraidWord n}

def parity (a : Int) : Bool := a % 2 == 1

private theorem parity_add (a b : Int) : parity (a+b) = (parity a ^^ parity b) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  unfold parity
  rw [Int.add_emod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide

theorem parity_mul (a b : Int) : parity (a*b) = (parity a && parity b) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  unfold parity
  rw [Int.mul_emod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide

theorem parity_sum (xs : List α) (f : α → Int) :
    parity (xs.map f).sum = sum xs (fun x => parity (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, parity_add, ih, sum_cons]

private theorem parity_ofNat (k : Nat) : parity (k : Int) = (k % 2 == 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parity, beq_iff_eq]
  omega

private theorem parity_cube_sign (bits : Fin m → Bool) (i : Fin m) :
    parity (CubeSigns.edgeSign bits i) = true := by
  unfold CubeSigns.edgeSign
  split <;> decide

/-- Sum the signed multiplicities of the uphill edges from one generator
to another. -/
def signedCoefficient (s t : State word) : Int :=
  ((List.finRange word.length).map fun i =>
    CubeSigns.edgeSign s.1.bits i * ((edge i s).count t : Int)).sum

private theorem parity_signedCoefficient (s t : State word) :
    parity (signedCoefficient s t) = coefficient (differential word s) t := by
  unfold signedCoefficient differential CubeDifferential.CubeSteps.differential coefficient
  rw [parity_sum, sum_flatMap]
  apply sum_congr
  intro i _
  rw [parity_mul, parity_cube_sign, Bool.true_and, parity_ofNat]
  exact (coefficient_count (edge i s) t).symm

/-- Apply the signed edge coefficients to an integral cochain. -/
def signedDifferential (v : State word → Int) : State word → Int :=
  fun t => ((states word).map fun s => v s * signedCoefficient s t).sum

def modTwo (v : State word → Int) : Vector (State word) := fun s => parity (v s)

theorem modTwo_signedDifferential (v : State word → Int) :
    modTwo (signedDifferential v) = (complex word).d (modTwo v) := by
  funext t
  change parity (((states word).map fun s => v s * signedCoefficient s t).sum) =
    sum (states word) (fun s => parity (v s) && coefficient (differential word s) t)
  rw [parity_sum]
  apply sum_congr
  intro s _
  rw [parity_mul, parity_signedCoefficient]

/-- The first correction has positive local sign at merges and negative
local sign at splits, in addition to the ordinary cube sign. -/
def signedCorrectionCoefficient (i : Fin word.length) (s t : State word) : Int :=
  let split := SaddleEnumeration.sameCircle (ConcreteCube.rows word s.1.bits)
    (BraidCubeDifferential.leftSource word i) (BraidCubeDifferential.rightSource word i)
  CubeSigns.edgeSign s.1.bits i * (if split then -1 else 1) *
    (if correctionCoefficient i s t then 1 else 0)

private theorem parity_signedCorrectionCoefficient (i : Fin word.length) (s t : State word) :
    parity (signedCorrectionCoefficient i s t) = correctionCoefficient i s t := by
  unfold signedCorrectionCoefficient
  rw [parity_mul, parity_mul, parity_cube_sign, Bool.true_and]
  split <;> cases correctionCoefficient i s t <;> decide

def signedCorrection (v : State word → Int) : State word → Int :=
  fun t => ((states word).map fun s =>
    ((List.finRange word.length).map fun i => v s * signedCorrectionCoefficient i s t).sum).sum

theorem modTwo_signedCorrection (v : State word → Int) :
    modTwo (signedCorrection v) = correction (modTwo v) := by
  funext t
  change parity (signedCorrection v t) = correction (modTwo v) t
  simp only [signedCorrection, correction, parity_sum, parity_mul, parity_signedCorrectionCoefficient, modTwo]

/-- Apply the integer label-raising operator by counting the individual
circles whose label change gives the target. -/
def integralRaise (v : State word → Int) : State word → Int :=
  fun t => ((states word).map fun s => v s * ((raisingCircles s t).length : Int)).sum

private theorem parity_raisingCircles (s t : State word) :
    parity ((raisingCircles s t).length : Int) = !(raisingCircles s t).isEmpty := by
  have atMostOne := raisingCircles_length_le_one s t
  cases h : raisingCircles s t with
  | nil => rfl
  | cons circle rest =>
    cases rest with
    | nil => rfl
    | cons other rest => simp [h] at atMostOne

theorem modTwo_integralRaise (v : State word → Int) :
    modTwo (integralRaise v) = raiseLabels (modTwo v) := by
  funext t
  change parity (integralRaise v t) = raiseLabels (modTwo v) t
  simp only [integralRaise, parity_sum, parity_mul, parity_raisingCircles, raiseLabels, modTwo]

theorem integralRaise_twice (v : State word → Int) (t : State word) :
    integralRaise (fun s => 2 * v s) t = 2 * integralRaise v t := by
  simp only [integralRaise, mul_sum_map, Int.mul_assoc]

theorem eq_twice_of_parity_false {a : Int} (even : parity a = false) : a = 2 * (a / 2) := by
  change ((a % 2 == 1) = false) at even
  have neitherOne : a % 2 ≠ 1 :=
    fun h => Bool.false_ne_true (even.symm.trans (beq_iff_eq.mpr h))
  omega

private theorem eq_twice_of_modTwo_zero {v : State word → Int} (vanishes : modTwo v = zero) :
    v = fun t => 2 * (v t / 2) := funext (fun t => eq_twice_of_parity_false (congrFun vanishes t))

/-- A lift of a mod-two cycle has even signed differential. Its half is
the cochain used in computing the first Bockstein. -/
theorem signedDifferential_eq_twice_of_cycle (v : State word → Int)
    (cycle : (complex word).d (modTwo v) = zero) :
    signedDifferential v = fun t => 2 * (signedDifferential v t / 2) :=
  eq_twice_of_modTwo_zero ((modTwo_signedDifferential v).trans cycle)

private theorem sum_const_zero (xs : List α) : (xs.map fun _ => (0 : Int)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simpa only [List.map_cons, List.sum_cons, Int.zero_add] using ih

private theorem sum_delta [BEq α] [LawfulBEq α] (basis : List α) (nodup : basis.Nodup)
    (a : α) (present : a ∈ basis) (f : α → Int) :
    ((basis.map fun x => if x == a then f x else 0)).sum = f a := by
  induction basis with
  | nil => exact (List.not_mem_nil present).elim
  | cons b rest ih =>
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp present with rfl | inRest
    · have allZero : (rest.map fun x => if x == a then f x else 0) = rest.map fun _ => 0 := by
        apply List.map_congr_left
        intro x hx
        have distinct : x ≠ a := fun eq => absent (eq ▸ hx)
        simp [distinct]
      rw [List.map_cons, List.sum_cons, allZero]
      simp [sum_const_zero]
    · have distinct : b ≠ a := fun eq => absent (eq.symm ▸ inRest)
      simp [distinct, ih nd inRest]

private theorem sum_count [BEq α] [LawfulBEq α] (basis : List α) (nodup : basis.Nodup)
    (complete : ∀ a, a ∈ basis) (xs : List α) (f : α → Int) :
    (basis.map fun x => (xs.count x : Int) * f x).sum = (xs.map f).sum := by
  induction xs with
  | nil => simp [sum_const_zero]
  | cons a rest ih =>
    have split (b : α) : ((a :: rest).count b : Int) * f b =
        (if b == a then f b else 0) + (rest.count b : Int) * f b := by
      by_cases same : b = a
      · subst b
        simp [Int.add_mul, Int.add_comm]
      · simp [List.count_cons_of_ne (Ne.symm same), same]
    rw [List.map_congr_left (fun x _ => split x), sum_add_map, sum_delta basis nodup a (complete a), ih]
    rfl

private theorem contracted_signedCoefficient (s t : State word) :
    (states word |>.map fun m => signedCoefficient s m * signedCoefficient m t).sum =
      (cubeSteps word).signedSquareCoefficient s t := by
  let indices := List.finRange word.length
  let sourceEdge (i : Fin word.length) (m : State word) := CubeSigns.edgeSign s.1.bits i * ((edge i s).count m : Int)
  let targetEdge (j : Fin word.length) (m : State word) := CubeSigns.edgeSign m.1.bits j * ((edge j m).count t : Int)
  change ((states word).map fun m =>
      (indices.map fun i => sourceEdge i m).sum * (indices.map fun j => targetEdge j m).sum).sum = _
  simp only [sum_map_mul, mul_sum_map]
  rw [BasepointSaddle.sum_swap (states word) indices]
  change (indices.map fun j => ((states word).map fun m =>
      (indices.map fun i => sourceEdge i m * targetEdge j m).sum).sum).sum =
    (indices.map fun i => (indices.map fun j => ((edge i s).map fun m =>
      CubeSigns.edgeSign s.1.bits i * CubeSigns.edgeSign m.1.bits j * ((edge j m).count t : Int)).sum).sum).sum
  rw [BasepointSaddle.sum_swap indices indices]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [BasepointSaddle.sum_swap (states word) indices]
  congr 1
  apply List.map_congr_left
  intro i _
  change ((states word).map fun m =>
      (CubeSigns.edgeSign s.1.bits i * ((edge i s).count m : Int)) *
        (CubeSigns.edgeSign m.1.bits j * ((edge j m).count t : Int))).sum = _
  simp only [Int.mul_assoc]
  rw [← mul_sum_map, sum_count (states word) (states_nodup word) mem_states, mul_sum_map]

/-- The signed path cancellation gives square zero on every integral
cochain. -/
theorem signedDifferential_square (v : State word → Int) :
    signedDifferential (signedDifferential v) = fun _ => 0 := by
  funext t
  change ((states word).map fun m =>
    ((states word).map fun s => v s * signedCoefficient s m).sum * signedCoefficient m t).sum = 0
  simp only [sum_map_mul, Int.mul_assoc]
  rw [BasepointSaddle.sum_swap (states word) (states word)]
  have zeroTerms : ((states word).map fun s =>
      ((states word).map fun m => v s * (signedCoefficient s m * signedCoefficient m t)).sum) =
      (states word).map fun _ => 0 := by
    apply List.map_congr_left
    intro s _
    rw [← mul_sum_map, contracted_signedCoefficient, signed_differential_squared, Int.mul_zero]
  rw [zeroTerms, sum_const_zero]

theorem signedDifferential_add (u v : State word → Int) :
    signedDifferential (fun t => u t + v t) = fun t => signedDifferential u t + signedDifferential v t := by
  funext t
  simp only [signedDifferential, Int.add_mul, sum_add_map]

theorem signedDifferential_scale (a : Int) (v : State word → Int) :
    signedDifferential (fun t => a * v t) = fun t => a * signedDifferential v t := by
  funext t
  simp only [signedDifferential, Int.mul_assoc, mul_sum_map]

theorem signedDifferential_zero (word : BraidWord n) :
    signedDifferential (fun _ : State word => 0) = fun _ => 0 := by
  funext t
  simp [signedDifferential, sum_const_zero]

theorem integralRaise_zero (word : BraidWord n) :
    integralRaise (fun _ : State word => 0) = fun _ => 0 := by
  funext t
  simp [integralRaise, sum_const_zero]

theorem modTwo_add (u v : State word → Int) :
    modTwo (fun t => u t + v t) = add (modTwo u) (modTwo v) := by
  funext t
  exact parity_add (u t) (v t)

def binaryLift (v : Vector (State word)) : State word → Int := fun t => if v t then 1 else 0

theorem modTwo_binaryLift (v : Vector (State word)) : modTwo (binaryLift v) = v := by
  funext t
  unfold modTwo binaryLift
  cases v t <;> decide

private def halfDifferential (v : Vector (State word)) : State word → Int :=
  fun t => signedDifferential (binaryLift v) t / 2

private theorem differential_binaryLift (z : (complex word).Cycle) :
    signedDifferential (binaryLift z.val) = fun t => 2 * halfDifferential z.val t := by
  apply signedDifferential_eq_twice_of_cycle
  rw [modTwo_binaryLift, z.property]

theorem signedDifferential_half_eq_zero (v : State word → Int)
    (cycle : (complex word).d (modTwo v) = zero) :
    signedDifferential (fun t => signedDifferential v t / 2) = fun _ => 0 := by
  have square := signedDifferential_square v
  rw [signedDifferential_eq_twice_of_cycle v cycle, signedDifferential_scale] at square
  funext t
  have atT := congrFun square t
  change 2 * signedDifferential (fun r => signedDifferential v r / 2) t = 0 at atT
  omega

def bocksteinLiftCycle (v : State word → Int)
    (cycle : (complex word).d (modTwo v) = zero) : (complex word).Cycle :=
  ⟨modTwo (fun t => signedDifferential v t / 2), by
    rw [← modTwo_signedDifferential, signedDifferential_half_eq_zero v cycle]
    rfl⟩

private def bocksteinCycle (z : (complex word).Cycle) : (complex word).Cycle :=
  bocksteinLiftCycle (binaryLift z.val) (by rw [modTwo_binaryLift, z.property])

/-- First Bockstein on the unreduced mod-two homology. It lifts a cycle
to the integers, takes the signed differential, divides by two, and
reduces modulo two. -/
def bockstein (word : BraidWord n) : (complex word).Homology → (complex word).Homology :=
  Quotient.lift (fun z => Quotient.mk _ (bocksteinCycle z)) (by
    rintro u v ⟨w, relation⟩
    let c : State word → Int := fun t =>
      (binaryLift u.val t + binaryLift v.val t) + signedDifferential (binaryLift w) t
    have even : modTwo c = zero := by
      change modTwo (fun t => (binaryLift u.val t + binaryLift v.val t) +
        signedDifferential (binaryLift w) t) = zero
      rw [modTwo_add, modTwo_add, modTwo_binaryLift, modTwo_binaryLift,
        modTwo_signedDifferential, modTwo_binaryLift, relation, add_self]
    let half : State word → Int := fun t => c t / 2
    have doubled : c = fun t => 2 * half t := eq_twice_of_modTwo_zero even
    have signedC : signedDifferential c = fun t => 2 * (halfDifferential u.val t + halfDifferential v.val t) := by
      change signedDifferential (fun t => (binaryLift u.val t + binaryLift v.val t) +
        signedDifferential (binaryLift w) t) = _
      rw [signedDifferential_add, signedDifferential_add, signedDifferential_square,
        differential_binaryLift u, differential_binaryLift v]
      funext t
      change 2 * halfDifferential u.val t + 2 * halfDifferential v.val t + 0 =
        2 * (halfDifferential u.val t + halfDifferential v.val t)
      omega
    have halfBoundary : signedDifferential half = fun t => halfDifferential u.val t + halfDifferential v.val t := by
      rw [doubled, signedDifferential_scale] at signedC
      funext t
      have atT := congrFun signedC t
      change 2 * signedDifferential half t = 2 * (halfDifferential u.val t + halfDifferential v.val t) at atT
      omega
    apply Quotient.sound
    refine ⟨modTwo half, ?_⟩
    change (complex word).d (modTwo half) = add (modTwo (halfDifferential u.val)) (modTwo (halfDifferential v.val))
    rw [← modTwo_signedDifferential, halfBoundary, modTwo_add])

/-- The first Bockstein may be computed using any integral lift of the
cycle. Two lifts differ by an even cochain after reduction mod two. -/
theorem bockstein_of_lift (v : State word → Int) (cycle : (complex word).d (modTwo v) = zero) :
    bockstein word (Quotient.mk _ ⟨modTwo v, cycle⟩) =
      Quotient.mk _ (bocksteinLiftCycle v cycle) := by
  let c : State word → Int := fun t => binaryLift (modTwo v) t + v t
  have even : modTwo c = zero := by
    change modTwo (fun t => binaryLift (modTwo v) t + v t) = zero
    rw [modTwo_add, modTwo_binaryLift, add_self]
  let half : State word → Int := fun t => c t / 2
  have signedC : signedDifferential c = fun t => 2 * (halfDifferential (modTwo v) t + signedDifferential v t / 2) := by
    change signedDifferential (fun t => binaryLift (modTwo v) t + v t) = _
    rw [signedDifferential_add, differential_binaryLift ⟨modTwo v, cycle⟩]
    have twice := signedDifferential_eq_twice_of_cycle v cycle
    funext t
    have atT := congrFun twice t
    change 2 * halfDifferential (modTwo v) t + signedDifferential v t =
      2 * (halfDifferential (modTwo v) t + signedDifferential v t / 2)
    omega
  have halfBoundary : signedDifferential half =
      fun t => halfDifferential (modTwo v) t + signedDifferential v t / 2 := by
    rw [eq_twice_of_modTwo_zero even, signedDifferential_scale] at signedC
    funext t
    have atT := congrFun signedC t
    change 2 * signedDifferential half t =
      2 * (halfDifferential (modTwo v) t + signedDifferential v t / 2) at atT
    omega
  apply Quotient.sound
  refine ⟨modTwo half, ?_⟩
  change (complex word).d (modTwo half) =
    add (modTwo (halfDifferential (modTwo v))) (modTwo (fun t => signedDifferential v t / 2))
  rw [← modTwo_signedDifferential, halfBoundary, modTwo_add]

private theorem modTwo_twice (v : State word → Int) : modTwo (fun t => 2 * v t) = zero := by
  have twice : (fun t => 2 * v t) = fun t => v t + v t := by
    funext t
    omega
  rw [twice, modTwo_add, add_self]

/-- An additive endomorphism commuting with the differential acts on
cycles and boundaries, and hence on ordinary unreduced homology. -/
def inducedHomologyMap (f : Vector (State word) → Vector (State word))
    (mapAdd : ∀ u v, f (add u v) = add (f u) (f v))
    (chain : ∀ v, (complex word).d (f v) = f ((complex word).d v)) :
    (complex word).Homology → (complex word).Homology := by
  have mapZero : f zero = zero := by
    have h := mapAdd zero zero
    rwa [add_self, add_self] at h
  refine Quotient.lift (fun z => Quotient.mk _ ⟨f z.val, by rw [chain, z.property, mapZero]⟩) ?_
  rintro u v ⟨w, boundary⟩
  apply Quotient.sound
  refine ⟨f w, ?_⟩
  change (complex word).d (f w) = add (f u.val) (f v.val)
  rw [chain, boundary, mapAdd]

section Commutator

variable (raiseZ correctionZ : (State word → Int) → State word → Int)
  (raiseF correctionF : Vector (State word) → Vector (State word))
  (commutator : ∀ z t, signedDifferential (raiseZ z) t =
    raiseZ (signedDifferential z) t + 2 * correctionZ z t)
  (raiseReduction : ∀ z, modTwo (raiseZ z) = raiseF (modTwo z))
  (correctionReduction : ∀ z, modTwo (correctionZ z) = correctionF (modTwo z))

include commutator raiseReduction in
theorem raise_chain_of_commutator (v : Vector (State word)) :
    (complex word).d (raiseF v) = raiseF ((complex word).d v) := by
  let z := binaryLift v
  have hz : modTwo z = v := modTwo_binaryLift v
  have identity := congrArg modTwo (funext (commutator z))
  rw [modTwo_signedDifferential, raiseReduction, modTwo_add, raiseReduction,
    modTwo_twice, add_zero, modTwo_signedDifferential, hz] at identity
  exact identity

include commutator correctionReduction in
theorem correction_chain_of_commutator
    (raiseZero : raiseZ (fun _ => 0) = fun _ => 0)
    (v : Vector (State word)) :
    (complex word).d (correctionF v) = correctionF ((complex word).d v) := by
  let z := binaryLift v
  have hz : modTwo z = v := modTwo_binaryLift v
  have twiceIdentity := congrArg signedDifferential (funext (commutator z))
  rw [signedDifferential_square, signedDifferential_add, signedDifferential_scale,
    funext (commutator (signedDifferential z)), signedDifferential_square, raiseZero] at twiceIdentity
  have even : (fun t => signedDifferential (correctionZ z) t + correctionZ (signedDifferential z) t) =
      fun _ => 0 := by
    funext t
    have h := congrFun twiceIdentity t
    change 0 = (0 + 2 * correctionZ (signedDifferential z) t) +
      2 * signedDifferential (correctionZ z) t at h
    omega
  have reduction := congrArg modTwo even
  rw [modTwo_add, modTwo_signedDifferential, correctionReduction, correctionReduction,
    modTwo_signedDifferential, hz] at reduction
  change add ((complex word).d (correctionF v)) (correctionF ((complex word).d v)) = zero at reduction
  have cancel := congrArg (fun w => add w (correctionF ((complex word).d v))) reduction
  simpa only [add_assoc, add_self, add_zero, zero_add] using cancel

include commutator raiseReduction correctionReduction in
/-- An integral commutator produces the Bockstein relation on the
homology of the executable unreduced cube. -/
theorem bockstein_commutator
    (raiseZero : raiseZ (fun _ => 0) = fun _ => 0)
    (raiseTwice : ∀ z t, raiseZ (fun s => 2 * z s) t = 2 * raiseZ z t)
    (raiseAdd : ∀ u v, raiseF (add u v) = add (raiseF u) (raiseF v))
    (correctionAdd : ∀ u v, correctionF (add u v) = add (correctionF u) (correctionF v))
    (h : (complex word).Homology) :
    let raiseH := inducedHomologyMap raiseF raiseAdd
      (raise_chain_of_commutator raiseZ correctionZ raiseF commutator raiseReduction)
    let correctionH := inducedHomologyMap correctionF correctionAdd
      (correction_chain_of_commutator raiseZ correctionZ correctionF commutator correctionReduction raiseZero)
    bockstein word (raiseH h) = (complex word).addClasses (raiseH (bockstein word h)) (correctionH h) := by
  dsimp only
  refine Quotient.inductionOn h ?_
  intro u
  let z := binaryLift u.val
  have hz : modTwo z = u.val := modTwo_binaryLift u.val
  have zCycle : (complex word).d (modTwo z) = zero := hz ▸ u.property
  have raisedCycle : (complex word).d (modTwo (raiseZ z)) = zero := by
    rw [raiseReduction, raise_chain_of_commutator raiseZ correctionZ raiseF commutator raiseReduction,
      zCycle]
    have h₀ := raiseAdd zero zero
    rwa [add_self, add_self] at h₀
  have uRep : u = ⟨modTwo z, zCycle⟩ := Subtype.ext hz.symm
  rw [uRep, bockstein_of_lift]
  have raisedRep : inducedHomologyMap raiseF raiseAdd
      (raise_chain_of_commutator raiseZ correctionZ raiseF commutator raiseReduction)
      (Quotient.mk _ ⟨modTwo z, zCycle⟩) = Quotient.mk _ ⟨modTwo (raiseZ z), raisedCycle⟩ := by
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (raiseReduction z).symm
  rw [raisedRep, bockstein_of_lift]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change modTwo (fun t => signedDifferential (raiseZ z) t / 2) =
    add (raiseF (modTwo (fun t => signedDifferential z t / 2))) (correctionF (modTwo z))
  rw [← raiseReduction, ← correctionReduction, ← modTwo_add]
  apply congrArg modTwo
  funext t
  exact BasepointSaddle.first_bockstein_on_lifts signedDifferential raiseZ correctionZ commutator raiseTwice
    z _ _ (signedDifferential_eq_twice_of_cycle z zCycle)
    (signedDifferential_eq_twice_of_cycle (raiseZ z) raisedCycle) t

end Commutator

theorem bockstein_square (h : (complex word).Homology) :
    bockstein word (bockstein word h) = (complex word).zeroClass := by
  refine Quotient.inductionOn h ?_
  intro z
  let half := halfDifferential z.val
  have closed : signedDifferential half = fun _ => 0 :=
    signedDifferential_half_eq_zero _ (by rw [modTwo_binaryLift, z.property])
  have reducedClosed : (complex word).d (modTwo half) = zero := by
    rw [← modTwo_signedDifferential, closed]
    rfl
  change bockstein word (Quotient.mk _ ⟨modTwo half, reducedClosed⟩) = _
  rw [bockstein_of_lift]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change modTwo (fun t => signedDifferential half t / 2) = zero
  rw [closed]
  rfl

/-- In the absence of integral classes killed by two, the first
Bockstein vanishes. The hypothesis gives boundary lifts for all integral
cycles whose doubles are boundaries. -/
theorem bockstein_zero_of_no_two_torsion
    (noTwoTorsion : ∀ v : State word → Int, signedDifferential v = (fun _ => 0) →
      (∃ w, signedDifferential w = fun t => 2 * v t) → ∃ w, signedDifferential w = v)
    (h : (complex word).Homology) : bockstein word h = (complex word).zeroClass := by
  refine Quotient.inductionOn h ?_
  intro z
  let half := halfDifferential z.val
  have closed : signedDifferential half = fun _ => 0 :=
    signedDifferential_half_eq_zero _ (by rw [modTwo_binaryLift, z.property])
  obtain ⟨w, boundary⟩ := noTwoTorsion half closed ⟨binaryLift z.val, differential_binaryLift z⟩
  apply Quotient.sound
  refine ⟨modTwo w, ?_⟩
  change (complex word).d (modTwo w) = add (modTwo half) zero
  rw [← modTwo_signedDifferential, boundary, add_zero]

end Jones.Khovanov.UnreducedCube
