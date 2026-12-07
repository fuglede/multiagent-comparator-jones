import Std

/-! Independent base-two-power digits for evaluating a family of signings together. -/
namespace Jones.BoundaryMatchingTransfer.PackedDigits

def pack (width : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2^width * pack width xs

def digit (width value lane : Nat) : Nat :=
  (value >>> (width*lane)) % 2^width

theorem pack_append (width : Nat) (xs ys : List Nat) :
    pack width (xs ++ ys) = pack width xs + (pack width ys <<< (width*xs.length)) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, pack, ih, Nat.shiftLeft_eq,
      Nat.mul_succ, Nat.pow_add, Nat.mul_add]
    ac_rfl

/-- A block of `2^depth` identical lanes, built by doubling. -/
def repeated (width value : Nat) : Nat → Nat
  | 0 => value
  | depth+1 =>
    let half := repeated width value depth
    half + (half <<< (width*2^depth))

theorem repeated_eq_pack (width value depth : Nat) :
    repeated width value depth = pack width (List.replicate (2^depth) value) := by
  induction depth with
  | zero => simp [repeated,pack]
  | succ depth ih =>
    rw [repeated, ih, Nat.pow_succ, Nat.mul_two, ← List.replicate_append_replicate,
      pack_append, List.length_replicate]

@[simp] theorem repeated_zero (width depth : Nat) : repeated width 0 depth = 0 := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [repeated, ih]

theorem pack_mul (width factor : Nat) (xs : List Nat) :
    pack width (xs.map (factor * ·)) = factor * pack width xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.map_cons, pack, ih, Nat.mul_add]
    ac_rfl

theorem pack_add (width : Nat) {xs ys : List Nat} (same : xs.length = ys.length) :
    pack width (xs.zipWith (· + ·) ys) = pack width xs + pack width ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have lengths : xs.length = ys.length := by simpa using same
      simp only [List.zipWith_cons_cons, pack, ih lengths, Nat.mul_add]
      ac_rfl

theorem pack_mod (width x : Nat) (xs : List Nat) (bound : x < 2^width) :
    pack width (x :: xs) % 2^width = x := by
  simp [pack, Nat.mod_eq_of_lt bound]

theorem pack_div (width x : Nat) (xs : List Nat) (bound : x < 2^width) :
    pack width (x :: xs) / 2^width = pack width xs := by
  simp [pack, Nat.add_mul_div_left, Nat.two_pow_pos, Nat.div_eq_of_lt bound]

theorem pack_bitwise (width : Nat) (f : Bool → Bool → Bool) (atZero : f false false = false)
    {xs ys : List Nat} (same : xs.length = ys.length)
    (boundsX : ∀ x ∈ xs, x < 2^width) (boundsY : ∀ y ∈ ys, y < 2^width) :
    Nat.bitwise f (pack width xs) (pack width ys) = pack width (xs.zipWith (Nat.bitwise f) ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [pack,List.zipWith_nil_left]
      rw [Nat.bitwise]
      simp
    | cons y ys => simp at same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have xBound := boundsX x (by simp)
      have yBound := boundsY y (by simp)
      have lengths : xs.length = ys.length := by simpa using same
      let v := Nat.bitwise f (pack width (x :: xs)) (pack width (y :: ys))
      have low : v % 2^width = Nat.bitwise f x y := by
        dsimp only [v]
        rw [Nat.bitwise_mod_two_pow atZero, pack_mod _ _ _ xBound, pack_mod _ _ _ yBound]
      have high : v / 2^width = pack width (xs.zipWith (Nat.bitwise f) ys) := by
        dsimp only [v]
        rw [Nat.bitwise_div_two_pow atZero, pack_div _ _ _ xBound, pack_div _ _ _ yBound]
        exact ih lengths (fun z hz => boundsX z (List.mem_cons_of_mem _ hz))
          (fun z hz => boundsY z (List.mem_cons_of_mem _ hz))
      change v = pack width ((x :: xs).zipWith (Nat.bitwise f) (y :: ys))
      rw [List.zipWith_cons_cons, pack, ← low, ← high, Nat.mod_add_div]

theorem digit_pack (width : Nat) (xs : List Nat)
    (bounds : ∀ x ∈ xs, x < 2^width) (lane : Nat) :
    digit width (pack width xs) lane = xs[lane]?.getD 0 := by
  induction xs generalizing lane with
  | nil => simp [digit, pack]
  | cons x xs ih =>
    have xBound := bounds x (by simp)
    cases lane with
    | zero => simpa [digit] using pack_mod width x xs xBound
    | succ k =>
      change digit width (pack width (x :: xs)) (k+1) = xs[k]?.getD 0
      unfold digit
      have first : pack width (x :: xs) >>> width = pack width xs := by
        rw [Nat.shiftRight_eq_div_pow, pack_div _ _ _ xBound]
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.shiftRight_add, first]
      exact ih (fun z hz => bounds z (List.mem_cons_of_mem _ hz)) k

theorem testBit_digit (width value lane bit : Nat) (within : bit < width) :
    (digit width value lane).testBit bit = value.testBit (width*lane+bit) := by
  simp [digit, within]


theorem pack_map_add (width : Nat) (xs : List α) (f g : α → Nat) :
    pack width (xs.map f) + pack width (xs.map g) = pack width (xs.map fun x => f x + g x) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.map_cons, pack]
    rw [← ih, Nat.mul_add]
    ac_rfl

theorem pack_map_sub (width : Nat) (xs : List α) (f g : α → Nat)
    (bounds : ∀ x ∈ xs, g x ≤ f x) :
    pack width (xs.map f) - pack width (xs.map g) = pack width (xs.map fun x => f x - g x) := by
  have partition := pack_map_add width xs g (fun x => f x - g x)
  have coordinates : (xs.map fun x => g x + (f x - g x)) = xs.map f := by
    exact List.map_congr_left (fun x hm => Nat.add_sub_of_le (bounds x hm))
  rw [coordinates] at partition
  omega

theorem pack_map_bitwise (width : Nat) (xs : List α) (f : Bool → Bool → Bool)
    (atZero : f false false = false) (a b : α → Nat)
    (aBound : ∀ x ∈ xs, a x < 2^width) (bBound : ∀ x ∈ xs, b x < 2^width) :
    Nat.bitwise f (pack width (xs.map a)) (pack width (xs.map b)) =
      pack width (xs.map fun x => Nat.bitwise f (a x) (b x)) := by
  have mapped : (xs.map a).zipWith (Nat.bitwise f) (xs.map b) =
      xs.map (fun x => Nat.bitwise f (a x) (b x)) := by
    induction xs with
    | nil => rfl
    | cons x tail ih => simp
  rw [pack_bitwise width f atZero (by simp), mapped]
  · intro y member
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp member
    exact aBound x hit
  · intro y member
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp member
    exact bBound x hit

end Jones.BoundaryMatchingTransfer.PackedDigits
