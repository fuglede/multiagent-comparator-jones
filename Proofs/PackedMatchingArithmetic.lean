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

theorem residue_mul (x y : Int) : (residue x * residue y) % payload = residue (x*y) := by
  have congruent := Int.mul_emod x y modulus
  have cast := congrArg Int.toNat congruent.symm
  rw [Int.toNat_emod (Int.mul_nonneg (nonnegative x) (nonnegative y)) (Int.le_of_lt modulus_pos),
    Int.toNat_mul (nonnegative x) (nonnegative y)] at cast
  exact cast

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

theorem lanes_const_of_length (xs : List α) (depth value : Nat) (length : xs.length = 2^depth) :
    lanes xs (fun _ => value) = repeated laneWidth value depth := by
  rw [lanes, List.map_const', length, repeated_eq_pack]

/-- Multiply every residue lane by the same negative factor. -/
def scaleNegative (factor guards full values : Nat) : Nat :=
  (factor * (guards-values)) &&& full

theorem scaleNegative_correct (xs : List α) (f : α → Int) (factor : Nat) (bound : factor ≤ 256) :
    scaleNegative factor (lanes xs fun _ => payload) (lanes xs fun _ => payload-1)
      (lanes xs fun x => residue (f x)) = lanes xs fun x => residue (-(factor : Int) * f x) := by
  have subtraction : lanes xs (fun _ => payload) - lanes xs (fun x => residue (f x)) =
      lanes xs (fun x => payload-residue (f x)) :=
    pack_map_sub laneWidth xs _ _ (fun x _ => Nat.le_of_lt (residue_small (f x)))
  have small (x : α) (_ : x ∈ xs) : factor*(payload-residue (f x)) < 2^laneWidth := by
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul bound (Nat.sub_le ..))
      (show 256*payload < 2^laneWidth by decide +kernel)
  have full : payload-1 < 2^laneWidth := maskSmall true
  unfold scaleNegative
  rw [subtraction, lanes_mul, lanes_and _ _ _ small (fun _ _ => full)]
  unfold lanes
  congr 1
  apply List.map_congr_left
  intro x _
  rw [show payload-1 = 2^payloadWidth-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  change (factor*(payload-residue (f x))) % payload = _
  rw [← Nat.mul_mod_mod factor (payload-residue (f x)), residue_neg]
  simpa only [Int.neg_mul, Int.mul_neg, Nat.zero_mul, Nat.add_zero, Int.ofNat_zero, Int.zero_mul, Int.add_zero] using
    residue_linear factor 0 (-f x) 0

/-- Leave a guard bit set exactly in the lanes whose two residues agree. -/
def equalLanes (depth left right : Nat) : Nat :=
  let guards := repeated laneWidth payload depth
  let full := repeated laneWidth (payload-1) depth
  guards - (((left ^^^ right) + full) &&& guards)

private theorem guardAfterAdd {value : Nat} (small : value < payload) :
    (value + (payload-1)) &&& payload = if value = 0 then 0 else payload := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((value+(payload-1)) &&& 2^payloadWidth).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases index : payloadWidth = i
  · subst i
    by_cases zero : value = 0
    · have below : value + (payload-1) < 2^payloadWidth := by
        change value + (payload-1) < payload
        unfold payload payloadWidth
        omega
      rw [Nat.testBit_lt_two_pow below, ite_eq_left zero]
      rfl
    · have lower : 2^payloadWidth ≤ value + (payload-1) := by
        change payload ≤ value + (payload-1)
        unfold payload payloadWidth
        omega
      have upper : value + (payload-1) < 2^(payloadWidth+1) := by
        unfold payload payloadWidth at small ⊢
        omega
      rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt lower upper, ite_eq_right zero]
      simp [payload]
  · by_cases zero : value = 0 <;> simp [zero,index,payload]

theorem equalLanes_correct (xs : List α) (depth : Nat) (f g : α → Nat) (length : xs.length = 2^depth)
    (boundF : ∀ x ∈ xs, f x < payload) (boundG : ∀ x ∈ xs, g x < payload) :
    equalLanes depth (lanes xs f) (lanes xs g) = lanes xs fun x => if f x = g x then payload else 0 := by
  have ltLane {z : Nat} (h : z < payload) : z < 2^laneWidth := Nat.lt_trans h payloadSmall
  have xors : lanes xs f ^^^ lanes xs g = lanes xs (fun x => f x ^^^ g x) :=
    pack_map_bitwise laneWidth xs Bool.xor rfl f g
      (fun x member => ltLane (boundF x member)) (fun x member => ltLane (boundG x member))
  have addL (a b : α → Nat) : lanes xs a + lanes xs b = lanes xs (fun x => a x+b x) :=
    pack_map_add laneWidth xs a b
  have xorSmall (x : α) (h : x ∈ xs) : f x ^^^ g x < payload :=
    Nat.xor_lt_two_pow (boundF x h) (boundG x h)
  have sumSmall (x : α) (h : x ∈ xs) : (f x ^^^ g x) + (payload-1) < 2^laneWidth := by
    have small := xorSmall x h
    unfold payload payloadWidth at small ⊢
    unfold laneWidth
    omega
  unfold equalLanes
  dsimp only
  rw [← lanes_const_of_length xs depth payload length, ← lanes_const_of_length xs depth (payload-1) length,
    xors, addL, lanes_and _ _ _ sumSmall (fun _ _ => payloadSmall)]
  rw [show lanes xs (fun _ => payload) - lanes xs (fun x => ((f x ^^^ g x) + (payload-1)) &&& payload) =
      lanes xs (fun x => payload-(((f x ^^^ g x) + (payload-1)) &&& payload)) from
    pack_map_sub laneWidth xs _ _ (fun x h => by rw [guardAfterAdd (xorSmall x h)]; split <;> omega)]
  unfold lanes
  apply congrArg (pack laneWidth)
  apply List.map_congr_left
  intro x h
  have equal : (f x ^^^ g x) = 0 ↔ f x = g x := by
    constructor
    · intro same
      have back := congrArg (fun y : Nat => y ^^^ g x) same
      simpa [Nat.xor_assoc] using back
    · intro same
      rw [same, Nat.xor_self]
  rw [guardAfterAdd (xorSmall x h)]
  by_cases same : f x = g x <;> simp [equal, same]

theorem testBit_guard_lane (xs : List α) (f : α → Nat) (bound : ∀ x ∈ xs, f x < 2^laneWidth)
    {i : Nat} {x : α} (atIndex : xs[i]? = some x) :
    (lanes xs f).testBit (laneWidth*i+payloadWidth) = (f x).testBit payloadWidth := by
  rw [← testBit_digit _ _ _ _ (by decide : payloadWidth < laneWidth)]
  unfold lanes
  rw [digit_pack, List.getElem?_map, atIndex]
  · rfl
  · exact fun y member => by
      obtain ⟨z,listed,rfl⟩ := List.mem_map.mp member
      exact bound z listed

end Jones.BoundaryMatchingTransfer.PackedMatchingArithmetic
