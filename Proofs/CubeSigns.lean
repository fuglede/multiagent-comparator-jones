import Statement

namespace Jones.Khovanov.CubeSigns

/-- Turn the indicated cube coordinate on. -/
def raise (bits : Fin n → Bool) (atIndex : Fin n) : Fin n → Bool :=
  fun i => if i = atIndex then true else bits i

def weight (bits : Fin n → Bool) (cut : Fin n) (i : Fin n) : Bool :=
  decide (i.val < cut.val) && bits i

def prefixHeight (bits : Fin n → Bool) (i : Fin n) : Nat :=
  (List.finRange n).countP (weight bits i)

def edgeSign (bits : Fin n → Bool) (i : Fin n) : Int :=
  if prefixHeight bits i % 2 = 0 then 1 else -1

private theorem count_raise (ports : List (Fin n)) (bits : Fin n → Bool) (i j : Fin n)
    (hi : bits i = false) :
    ports.countP (weight (raise bits i) j) =
      ports.countP (weight bits j) + if i.val < j.val then ports.count i else 0 := by
  induction ports with
  | nil => simp
  | cons a rest ih =>
    by_cases h : a = i
    · subst a
      by_cases hj : i.val < j.val
      · simp [weight, raise, hi, hj, ih, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm]
      · simp [weight, raise, hi, hj, ih]
    · have ha : weight (raise bits i) j a = weight bits j a := by simp [weight, raise, h]
      by_cases hj : i.val < j.val
      · simp [List.countP_cons, ha, h, hj, ih, Nat.add_assoc, Nat.add_comm]
      · simp [List.countP_cons, ha, hj, ih]

theorem prefixHeight_raise {bits : Fin n → Bool} {i j : Fin n} (hi : bits i = false) :
    prefixHeight (raise bits i) j =
      prefixHeight bits j + if i.val < j.val then 1 else 0 := by
  unfold prefixHeight
  rw [count_raise _ _ i j hi]
  have count := (List.nodup_iff_count_of_mem.mp (List.nodup_finRange n)) i (by simp)
  rw [count]

/-- The two paths on a square have the same endpoints and opposite cube signs. -/
theorem square_sign (bits : Fin n → Bool) {i j : Fin n} (hij : i ≠ j)
    (hi : bits i = false) (hj : bits j = false) :
    edgeSign bits i * edgeSign (raise bits i) j =
      -(edgeSign bits j * edgeSign (raise bits j) i) := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have flipParity (a : Nat) :
      (if (a + 1) % 2 = 0 then (1 : Int) else -1) =
        -(if a % 2 = 0 then (1 : Int) else -1) := by
    split <;> split <;> first | rfl | omega
  unfold edgeSign
  rw [prefixHeight_raise hi, prefixHeight_raise hj]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hg : ¬ j.val < i.val := by omega
    simp [hlt, hg, flipParity, Int.mul_comm, Int.mul_neg]
  · have hng : ¬ i.val < j.val := by omega
    simp [hng, hgt, flipParity, Int.mul_comm, Int.neg_mul]

end Jones.Khovanov.CubeSigns
