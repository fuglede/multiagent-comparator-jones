import Proofs.SplitConflictRankTwoEndpoint

/-! Collapse signed subset sums with a linear dependence on selection size. -/
namespace Jones.Khovanov.Adequacy

/-- A function of the selected elements with a separate size moment. -/
def signedSubsetMoment (f g : List α → Int) (xs : List α) : Int :=
  signedSubsetSum (fun chosen => f chosen + (chosen.length : Int) * g chosen) xs

private theorem signedSubsetMoment_perm {xs ys : List α} (permutation : xs.Perm ys) (f g : List α → Int)
    (sameF : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → f xs = f ys)
    (sameG : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → g xs = g ys) :
    signedSubsetMoment f g xs = signedSubsetMoment f g ys := by
  unfold signedSubsetMoment signedSubsetSum
  apply subsetSum_perm permutation
  intro a b p
  simp only [p.length_eq, sameF (fun _ => p.mem_iff), sameG (fun _ => p.mem_iff)]

private theorem signed_type_block_sum (x : α) (n : Nat) (positive : 0 < n) (a b c : Int) :
    signedSubsetSum (fun chosen => (if chosen = [] then a else b) + (chosen.length : Int) * c) (List.replicate n x) =
      a - (b + if n = 1 then c else 0) := by
  classical
  let xs := List.replicate n x
  have size : xs.length = n := List.length_replicate
  have nonempty : xs ≠ [] := by intro nil; simp [nil] at size; omega
  have separate (chosen : List α) :
      paritySign (chosen.length : Int) * ((if chosen = [] then a else b) + (chosen.length : Int) * c) =
      ((if chosen = [] then a else 0) + b * (if chosen = [] then 0 else paritySign (chosen.length : Int))) +
        c * signedSize chosen := by
    cases chosen with
    | nil => simp [signedSize, paritySign]
    | cons x tail =>
      simp only [List.cons_ne_nil, ite_false, Int.zero_add, Int.mul_add, signedSize]
      ac_rfl
  change sumOverSubsets (fun chosen => paritySign (chosen.length : Int) *
    ((if chosen = [] then a else b) + (chosen.length : Int) * c)) xs = _
  rw [funext separate,
    subsetSum_add, subsetSum_add, sum_only_empty, subsetSum_mul, subsetSum_nonempty_parity nonempty,
    subsetSum_mul, sum_signed_size, size]
  split <;> simp <;> omega

private theorem moment_sum_over_block (x : α) (n : Nat) (positive : 0 < n) (fixed : List α)
    (f g : List α → Int)
    (sameF : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → f xs = f ys)
    (sameG : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → g xs = g ys) :
    signedSubsetSum (fun chosen => f (fixed ++ chosen) + ((fixed ++ chosen).length : Int) * g (fixed ++ chosen))
      (List.replicate n x) =
      f fixed + (fixed.length : Int) * g fixed -
        (f (x :: fixed) + (if n = 1 then g (x :: fixed) else 0) + (fixed.length : Int) * g (x :: fixed)) := by
  unfold signedSubsetSum
  calc
    _ = signedSubsetSum (fun chosen =>
        (if chosen = [] then f fixed + (fixed.length : Int) * g fixed
          else f (x :: fixed) + (fixed.length : Int) * g (x :: fixed)) + (chosen.length : Int) * g (x :: fixed))
        (List.replicate n x) := by
      apply subsetSum_congr (List.replicate n x)
      intro chosen subset
      congr 1
      by_cases empty : chosen = []
      · simp [empty]
      · have member : ∀ y, y ∈ fixed ++ chosen ↔ y ∈ x :: fixed := by
          intro y
          rw [List.mem_append, List.mem_cons]
          have eq : ∀ z ∈ chosen, z = x := fun z hz => (List.mem_replicate.mp (subset hz)).2
          obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil chosen empty
          exact ⟨fun h => h.elim Or.inr (fun h => Or.inl (eq y h)),
            fun h => h.elim (fun h => Or.inr (h.symm ▸ (eq z hz ▸ hz))) Or.inl⟩
        simp only [sameF member, sameG member, ite_eq_right empty, List.length_append, Int.natCast_add, Int.add_mul,
          Int.add_assoc]
    _ = _ := by
      rw [signed_type_block_sum x n positive]
      ac_rfl

private theorem signedSubsetMoment_block (x : α) (n : Nat) (positive : 0 < n) (xs : List α)
    (f g : List α → Int)
    (sameF : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → f xs = f ys)
    (sameG : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → g xs = g ys) :
    signedSubsetMoment f g (List.replicate n x ++ xs) = signedSubsetMoment f g xs -
      signedSubsetMoment (fun ys => f (x :: ys) + if n = 1 then g (x :: ys) else 0) (fun ys => g (x :: ys)) xs := by
  rw [signedSubsetMoment_perm List.perm_append_comm f g sameF sameG]
  simp only [signedSubsetMoment, signedSubsetSum]
  rw [Int.sub_eq_add_neg, ← Int.neg_one_mul (sumOverSubsets _ _), ← subsetSum_mul, ← subsetSum_add, subsetSum_append]
  apply subsetSum_congr xs
  intro picked _
  have factor : sumOverSubsets (fun chosen => paritySign (((picked ++ chosen).length : Nat) : Int) *
      (f (picked ++ chosen) + ((picked ++ chosen).length : Int) * g (picked ++ chosen))) (List.replicate n x) =
      paritySign (picked.length : Int) * signedSubsetSum (fun chosen =>
        f (picked ++ chosen) + ((picked ++ chosen).length : Int) * g (picked ++ chosen)) (List.replicate n x) := by
    rw [signedSubsetSum, ← subsetSum_mul]
    apply subsetSum_congr (List.replicate n x)
    intro chosen _
    rw [List.length_append, Int.natCast_add, paritySign_add, Int.mul_assoc]
  rw [factor, moment_sum_over_block x n positive picked f g sameF sameG]
  rw [Int.mul_sub, Int.neg_one_mul, Int.sub_eq_add_neg]

/-- Each occupied type contributes one representative with a flag for
whether its full group has exactly one member. -/
def momentRepresentatives (groups : List (α × Nat)) : List (α × Bool) :=
  groups.filterMap fun (x, n) => if n = 0 then none else some (x, n == 1)

/-- The sign sum and first moment with unused repeated selections summed out. -/
def representativeSubsetMoment (f g : List α → Int) (xs : List (α × Bool)) : Int :=
  signedSubsetSum (fun chosen => f (chosen.map Prod.fst) +
    (chosen.countP Prod.snd : Int) * g (chosen.map Prod.fst)) xs

/-- At first order each type contributes through its presence and whether
it is a singleton. Arbitrary multiplicities are summed exactly. -/
theorem signedSubsetMoment_eq_representatives (f g : List α → Int) (groups : List (α × Nat))
    (sameF : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → f xs = f ys)
    (sameG : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → g xs = g ys) :
    signedSubsetMoment f g (groups.flatMap fun (x, n) => List.replicate n x) =
      representativeSubsetMoment f g (momentRepresentatives groups) := by
  induction groups generalizing f g with
  | nil => rfl
  | cons pair groups ih =>
    obtain ⟨x, n⟩ := pair
    cases n with
    | zero =>
      simpa [momentRepresentatives] using ih f g sameF sameG
    | succ n =>
      simp only [List.flatMap_cons, momentRepresentatives, List.filterMap_cons, Nat.succ_ne_zero, ite_false]
      rw [signedSubsetMoment_block x (n + 1) (by omega) _ f g sameF sameG, ih f g sameF sameG]
      have prefixed {a b : List α} (same : ∀ z, z ∈ a ↔ z ∈ b) : ∀ z, z ∈ x :: a ↔ z ∈ x :: b :=
        fun z => by simp only [List.mem_cons, same z]
      rw [ih _ _ (fun h => by rw [sameF (prefixed h), sameG (prefixed h)]) (fun h => sameG (prefixed h))]
      unfold representativeSubsetMoment
      rw [signedSubsetSum_cons]
      congr 1
      apply congrArg (fun f => signedSubsetSum f (momentRepresentatives groups))
      funext chosen
      simp only [List.map_cons, List.countP_cons, Int.natCast_add]
      by_cases single : n = 0
      · simp [single, Int.add_mul]; omega
      · simp [single]

end Jones.Khovanov.Adequacy
