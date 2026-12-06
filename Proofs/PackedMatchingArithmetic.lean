import Proofs.PackedMatchingDigits

namespace Jones.BoundaryMatchingTransfer.PackedMatchingArithmetic

open PackedDigits

def payloadWidth : Nat := 128
def laneWidth : Nat := 137
def payload : Nat := 2^payloadWidth

def mask (positive : Bool) : Nat := if positive then payload-1 else 0

def lanes (xs : List α) (f : α → Nat) : Nat := pack laneWidth (xs.map f)

def nonLoop (positiveMask negativeMask direct cap : Nat) : Nat :=
  ((16*direct + 4*cap) &&& positiveMask) + ((16*direct + 64*cap) &&& negativeMask)

def loop (guards positiveMask negativeMask direct : Nat) : Nat :=
  let opposite := guards - direct
  (opposite &&& positiveMask) + ((256*opposite) &&& negativeMask)

def nonLoopDigit (positive : Bool) (x y : Nat) : Nat :=
  (16*x + (if positive then 4 else 64)*y) % payload

def loopDigit (positive : Bool) (x : Nat) : Nat :=
  ((if positive then 1 else 256) * (payload-x)) % payload

private theorem payloadSmall : payload < 2^laneWidth := by decide +kernel

private theorem maskSmall (positive : Bool) : mask positive < 2^laneWidth := by
  cases positive <;> decide +kernel

private theorem lanes_mul (xs : List α) (f : α → Nat) (k : Nat) :
    k * lanes xs f = lanes xs (fun x => k*f x) := by
  exact (by simp only [lanes, ← pack_mul, List.map_map, Function.comp_def])

private theorem lanes_and (xs : List α) (f g : α → Nat)
    (boundsF : ∀ x ∈ xs, f x < 2^laneWidth) (boundsG : ∀ x ∈ xs, g x < 2^laneWidth) :
    lanes xs f &&& lanes xs g = lanes xs (fun x => f x &&& g x) :=
  pack_map_bitwise laneWidth xs and rfl f g boundsF boundsG

private theorem nonLoopSmall {x y : Nat} (hx : x < payload) (hy : y < payload) :
    16*x + 64*y < 2^laneWidth := by
  unfold payload payloadWidth at hx hy
  unfold laneWidth
  omega

theorem nonLoop_correct (xs : List α) (positive : α → Bool) (d c : α → Nat)
    (boundD : ∀ x ∈ xs, d x < payload) (boundC : ∀ x ∈ xs, c x < payload) :
    nonLoop (lanes xs (fun x => mask (positive x))) (lanes xs (fun x => mask (!positive x)))
      (lanes xs d) (lanes xs c) =
      lanes xs (fun x => nonLoopDigit (positive x) (d x) (c x)) := by
  unfold nonLoop
  simp only [lanes_mul]
  have addL (f g : α → Nat) : lanes xs f + lanes xs g = lanes xs (fun x => f x+g x) :=
    pack_map_add laneWidth xs f g
  simp only [addL]
  have small (x : α) (hx : x ∈ xs) : 16*d x + 64*c x < 2^laneWidth :=
    nonLoopSmall (boundD x hx) (boundC x hx)
  rw [lanes_and _ _ _ (by intro x hx; have h := small x hx; omega) (by intro x _; apply maskSmall),
    lanes_and _ _ _ small (by intro x _; apply maskSmall), addL]
  unfold lanes
  congr 1
  apply List.map_congr_left
  intro x _
  cases positive x <;>
    simp [nonLoopDigit, mask, payload, Nat.and_two_pow_sub_one_eq_mod]

theorem loop_correct (xs : List α) (positive : α → Bool) (d : α → Nat)
    (bound : ∀ x ∈ xs, d x < payload) :
    loop (lanes xs (fun _ => payload)) (lanes xs (fun x => mask (positive x)))
      (lanes xs (fun x => mask (!positive x))) (lanes xs d) =
      lanes xs (fun x => loopDigit (positive x) (d x)) := by
  unfold loop
  dsimp only
  have sub : lanes xs (fun _ => payload) - lanes xs d = lanes xs (fun x => payload-d x) :=
    pack_map_sub laneWidth xs _ _ (fun x hx => Nat.le_of_lt (bound x hx))
  rw [sub, lanes_mul, lanes_and _ _ _ (by intro x _; have h := payloadSmall; omega)
    (by intro x _; apply maskSmall)]
  have scaledSmall : ∀ x ∈ xs, 256*(payload-d x) < 2^laneWidth := by
    intro x _
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 256 (Nat.sub_le ..))
      (show 256*payload < 2^laneWidth by decide +kernel)
  rw [lanes_and _ _ _ scaledSmall (by intro x _; apply maskSmall)]
  unfold lanes
  rw [pack_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  cases positive x <;>
    simp [loopDigit, mask, payload, Nat.and_two_pow_sub_one_eq_mod]

private def modulus : Int := Int.ofNat payload

def residue (x : Int) : Nat := (x % modulus).toNat

private theorem modulus_pos : 0 < modulus := by decide +kernel

private theorem nonnegative (x : Int) : 0 ≤ x % modulus :=
  Int.emod_nonneg _ (Int.ne_of_gt modulus_pos)

theorem residue_small (x : Int) : residue x < payload := by
  have bound := Int.emod_lt_of_pos x modulus_pos
  apply Int.ofNat_lt.mp
  change ↑((x % modulus).toNat) < modulus
  rw [Int.toNat_of_nonneg (nonnegative x)]
  exact bound

theorem residue_linear (a b : Nat) (x y : Int) :
    (a*residue x+b*residue y) % payload = residue ((a : Int)*x+(b : Int)*y) := by
  have multiply (k z : Int) : (k*(z%modulus))%modulus = (k*z)%modulus := by
    rw [Int.mul_emod k (z%modulus), Int.emod_emod, ← Int.mul_emod]
  have congruent : ((a : Int)*(x%modulus)+(b : Int)*(y%modulus)) % modulus =
      ((a : Int)*x+(b : Int)*y) % modulus := by
    rw [Int.add_emod, multiply, multiply, ← Int.add_emod]
  have first : 0 ≤ (a : Int)*(x%modulus) := Int.mul_nonneg (by omega) (nonnegative x)
  have last : 0 ≤ (b : Int)*(y%modulus) := Int.mul_nonneg (by omega) (nonnegative y)
  have eq := congrArg Int.toNat congruent
  rw [Int.toNat_emod (Int.add_nonneg first last) (Int.le_of_lt modulus_pos),
    Int.toNat_add first last, Int.toNat_mul (by omega : 0 ≤ (a : Int)) (nonnegative x),
    Int.toNat_mul (by omega : 0 ≤ (b : Int)) (nonnegative y)] at eq
  exact eq

theorem nonLoopDigit_residue (positive : Bool) (x y : Int) :
    nonLoopDigit positive (residue x) (residue y) =
      residue (16*x+(if positive then 4 else 64)*y) := by
  cases positive with
  | false => exact residue_linear 16 64 x y
  | true => exact residue_linear 16 4 x y

private theorem residue_neg (x : Int) : (payload - residue x) % payload = residue (-x) := by
  have subtraction : ((payload-residue x : Nat) : Int) = modulus - x%modulus := by
    rw [Int.natCast_sub (Nat.le_of_lt (residue_small x))]
    change modulus - ↑((x % modulus).toNat) = _
    rw [Int.toNat_of_nonneg (nonnegative x)]
  have equality : (modulus - x%modulus) % modulus = (-x) % modulus := by
    calc
      _ = (0 - x%modulus) % modulus := by
        rw [Int.sub_emod, Int.emod_self, Int.emod_emod]
      _ = (0-x) % modulus := by
        rw [Int.sub_emod (0 : Int) (x%modulus), Int.emod_emod, ← Int.sub_emod]
      _ = _ := by simp
  have eq : (((payload-residue x : Nat) : Int) % modulus) = (-x) % modulus :=
    by rw [subtraction]; exact equality
  have projected := congrArg Int.toNat eq
  rw [Int.toNat_emod (Int.natCast_nonneg _) (Int.le_of_lt modulus_pos)] at projected
  exact projected

theorem loopDigit_residue (positive : Bool) (x : Int) :
    loopDigit positive (residue x) = residue ((if positive then 1 else 256) * -x) := by
  let factor : Nat := if positive then 1 else 256
  have fact : (factor * (payload-residue x)) % payload = residue ((factor : Int)* -x) := by
    rw [← Nat.mul_mod_mod factor (payload-residue x), residue_neg]
    simpa only [Nat.zero_mul, Nat.add_zero, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
      using residue_linear factor 0 (-x) 0
  cases positive <;> exact fact

/-- Compare two packed vectors without extracting a digit for each lane. The
guard bit is set precisely when adding the payload mask to a nonzero XOR digit. -/
def allDifferent (xs : List α) (a b : Nat) : Bool :=
  let guards := lanes xs (fun _ => payload)
  (((a ^^^ b) + lanes xs (fun _ => payload-1)) &&& guards) == guards

private theorem lanes_eq_pointwise (xs : List α) (a b : α → Nat)
    (boundA : ∀ x ∈ xs, a x < 2^laneWidth) (boundB : ∀ x ∈ xs, b x < 2^laneWidth)
    (equal : lanes xs a = lanes xs b) : ∀ x ∈ xs, a x = b x := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro x member
    have aBound := boundA y List.mem_cons_self
    have bBound := boundB y List.mem_cons_self
    rcases List.mem_cons.mp member with rfl | inTail
    · have low := congrArg (· % 2^laneWidth) equal
      change pack laneWidth (a x :: ys.map a) % 2^laneWidth =
        pack laneWidth (b x :: ys.map b) % 2^laneWidth at low
      rwa [pack_mod _ _ _ aBound, pack_mod _ _ _ bBound] at low
    · have high := congrArg (· / 2^laneWidth) equal
      change pack laneWidth (a y :: ys.map a) / 2^laneWidth =
        pack laneWidth (b y :: ys.map b) / 2^laneWidth at high
      rw [pack_div _ _ _ aBound, pack_div _ _ _ bBound] at high
      exact ih (fun z hz => boundA z (List.mem_cons_of_mem _ hz))
        (fun z hz => boundB z (List.mem_cons_of_mem _ hz)) high x inTail

theorem allDifferent_sound (xs : List α) (a b : α → Nat)
    (boundA : ∀ x ∈ xs, a x < payload) (boundB : ∀ x ∈ xs, b x < payload)
    (different : allDifferent xs (lanes xs a) (lanes xs b) = true) :
    ∀ x ∈ xs, a x ≠ b x := by
  have xorEq : lanes xs a ^^^ lanes xs b = lanes xs (fun x => a x ^^^ b x) :=
    pack_map_bitwise laneWidth xs bne rfl a b
      (fun x h => Nat.lt_trans (boundA x h) payloadSmall)
      (fun x h => Nat.lt_trans (boundB x h) payloadSmall)
  have sumSmall (x : α) (member : x ∈ xs) : (a x ^^^ b x) + (payload-1) < 2^laneWidth := by
    have diff : (a x ^^^ b x) < payload := Nat.xor_lt_two_pow (boundA x member) (boundB x member)
    have width : 2*payload < 2^laneWidth := by decide +kernel
    omega
  let flags := fun x => ((a x ^^^ b x) + (payload-1)) &&& payload
  have flagSmall (x : α) : flags x < 2^laneWidth := Nat.and_lt_two_pow _ payloadSmall
  have equal : lanes xs flags = lanes xs (fun _ => payload) := by
    have represented := beq_iff_eq.mp different
    change (((lanes xs a ^^^ lanes xs b) + lanes xs (fun _ => payload-1)) &&&
      lanes xs (fun _ => payload)) = lanes xs (fun _ => payload) at represented
    rw [xorEq, show lanes xs (fun x => a x ^^^ b x) + lanes xs (fun _ => payload-1) =
      lanes xs (fun x => (a x ^^^ b x) + (payload-1)) from pack_map_add _ _ _ _,
      lanes_and xs _ _ sumSmall (fun _ _ => payloadSmall)] at represented
    exact represented
  intro x member same
  have flagEq := lanes_eq_pointwise xs flags (fun _ => payload)
    (fun y _ => flagSmall y) (fun _ _ => payloadSmall) equal x member
  have impossible : ((payload-1) &&& payload) ≠ payload := by decide +kernel
  change (((a x ^^^ b x) + (payload-1)) &&& payload) = payload at flagEq
  rw [same,Nat.xor_self,Nat.zero_add] at flagEq
  exact impossible flagEq

theorem allDifferent_complete (xs : List α) (a b : α → Nat)
    (boundA : ∀ x ∈ xs, a x < payload) (boundB : ∀ x ∈ xs, b x < payload)
    (different : ∀ x ∈ xs, a x ≠ b x) : allDifferent xs (lanes xs a) (lanes xs b) = true := by
  have xorEq : lanes xs a ^^^ lanes xs b = lanes xs (fun x => a x ^^^ b x) :=
    pack_map_bitwise laneWidth xs bne rfl a b
      (fun x h => Nat.lt_trans (boundA x h) payloadSmall)
      (fun x h => Nat.lt_trans (boundB x h) payloadSmall)
  have sumSmall (x : α) (member : x ∈ xs) : (a x ^^^ b x) + (payload-1) < 2^laneWidth := by
    have diff : (a x ^^^ b x) < payload := Nat.xor_lt_two_pow (boundA x member) (boundB x member)
    have width : 2*payload < 2^laneWidth := by decide +kernel
    omega
  unfold allDifferent
  apply beq_iff_eq.mpr
  rw [xorEq, show lanes xs (fun x => a x ^^^ b x) + lanes xs (fun _ => payload-1) =
    lanes xs (fun x => (a x ^^^ b x) + (payload-1)) from pack_map_add _ _ _ _,
    lanes_and xs _ _ sumSmall (fun _ _ => payloadSmall)]
  unfold lanes
  congr 1
  apply List.map_congr_left
  intro x member
  have nonzero : 0 < (a x ^^^ b x) := by
    apply Nat.pos_of_ne_zero
    intro zero
    have same := congrArg (· ^^^ b x) zero
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at same
    exact different x member same
  have bounded : (a x ^^^ b x) < payload := Nat.xor_lt_two_pow (boundA x member) (boundB x member)
  have set : ((a x ^^^ b x) + (payload-1)).testBit payloadWidth = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      (by
        change payload ≤ _
        omega) (by
        change _ < 2 * payload
        omega)
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [Nat.testBit_and]
  change (_ && (2^payloadWidth).testBit bit) = (2^payloadWidth).testBit bit
  by_cases same : payloadWidth = bit
  · subst bit
    simp [set]
  · simp [Nat.testBit_two_pow_of_ne same]

end Jones.BoundaryMatchingTransfer.PackedMatchingArithmetic
