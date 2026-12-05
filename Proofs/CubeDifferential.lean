import Proofs.CubeSigns

namespace Jones.Khovanov.CubeDifferential

/-- An unsigned finite cube differential on a common type of basis elements.
A repeated output represents its multiplicity. -/
structure CubeSteps (n : Nat) (α : Type) where
  bits : α → Fin n → Bool
  edge : Fin n → α → List α
  disabled : ∀ i source, bits source i = true → edge i source = []
  raised : ∀ i source target, target ∈ edge i source → bits target i = true
  unchanged : ∀ i j source target, i ≠ j → target ∈ edge i source →
    bits target j = bits source j
  face : ∀ i j source, i ≠ j → bits source i = false → bits source j = false →
    ((edge i source).flatMap (edge j)).Perm ((edge j source).flatMap (edge i))

namespace CubeSteps

variable {α : Type} {n : Nat} (cube : CubeSteps n α)

/-- The output list of the sum of all uphill edges. -/
def differential (source : α) : List α :=
  (List.finRange n).flatMap fun i => cube.edge i source

private theorem path_diagonal (i : Fin n) (source : α) :
    (cube.edge i source).flatMap (cube.edge i) = [] :=
  List.flatMap_eq_nil_iff.2 fun target ht =>
    cube.disabled i target (cube.raised i source target ht)

private theorem path_second_disabled (i j : Fin n) (source : α) (ne : i ≠ j)
    (hj : cube.bits source j = true) :
    (cube.edge i source).flatMap (cube.edge j) = [] :=
  List.flatMap_eq_nil_iff.2 fun target ht =>
    cube.disabled j target ((cube.unchanged i j source target ne ht).trans hj)

private theorem paths_commute (i j : Fin n) (source : α) :
    ((cube.edge i source).flatMap (cube.edge j)).Perm
      ((cube.edge j source).flatMap (cube.edge i)) := by
  by_cases ne : i = j
  · subst j
    rfl
  · cases hi : cube.bits source i with
    | true =>
      rw [cube.disabled i source hi, cube.path_second_disabled j i source (Ne.symm ne) hi]
      rfl
    | false =>
      cases hj : cube.bits source j with
      | true =>
        rw [cube.path_second_disabled i j source ne hj, cube.disabled j source hj]
        rfl
      | false => exact cube.face i j source ne hi hj

private theorem sum_map_add {ι : Type} (xs : List ι) (f g : ι → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [ih, Nat.add_assoc, Nat.add_left_comm]

private theorem sum_comm {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι → κ → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [List.map_cons, List.sum_cons] using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add, ih]

private def pairSum {ι : Type} (indices : List ι) (c : ι → ι → Nat) : Nat :=
  (indices.map fun i => (indices.map (c i)).sum).sum

private theorem pairSum_even {ι : Type} (indices : List ι) (c : ι → ι → Nat)
    (diag : ∀ i, c i i = 0) (sym : ∀ i j, c i j = c j i) :
    pairSum indices c % 2 = 0 := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    have cross : (rest.map fun j => c j i).sum = (rest.map (c i)).sum := by
      congr 1
      exact List.map_congr_left (fun j _ => sym j i)
    unfold pairSum at ih ⊢
    simp only [List.map_cons, List.sum_cons, diag, Nat.zero_add]
    rw [sum_map_add, cross]
    omega

private theorem two_step_count [BEq α] (source target : α) :
    (((cube.differential source).flatMap cube.differential).count target) =
      pairSum (List.finRange n) (fun i j => ((cube.edge i source).flatMap (cube.edge j)).count target) := by
  unfold differential pairSum
  rw [List.flatMap_assoc]
  simp only [List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def, List.count_flatMap]
  exact sum_comm _ _ _

/-- If every unsigned face commutes, the square of the differential has
even multiplicity on each basis element, hence vanishes over F₂. -/
theorem differential_squared_mod_two [BEq α] (source target : α) :
    (((cube.differential source).flatMap cube.differential).count target) % 2 = 0 := by
  rw [cube.two_step_count]
  apply pairSum_even
  · intro i
    rw [cube.path_diagonal i source]
    rfl
  · intro i j
    exact (cube.paths_commute i j source).count_eq target

open CubeSigns

private theorem target_bits (i : Fin n) (source target : α) (h : target ∈ cube.edge i source) :
    cube.bits target = raise (cube.bits source) i := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [raise] using cube.raised i source target h
  · have eq := cube.unchanged i j source target (Ne.symm hj) h
    simpa [raise, hj] using eq

private def signedPaths [BEq α] (i j : Fin n) (source target : α) : Int :=
  ((cube.edge i source).map fun middle =>
    edgeSign (cube.bits source) i * edgeSign (cube.bits middle) j *
      ((cube.edge j middle).count target : Int)).sum

private theorem mul_sum_map {ι : Type} (xs : List ι) (f : ι → Int) (a : Int) :
    ((xs.map fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Int.mul_add, ih]

private theorem sum_natCast {ι : Type} (xs : List ι) (f : ι → Nat) :
    ((xs.map fun x => (f x : Int))).sum = ((xs.map f).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem signedPaths_eq_sign_mul [BEq α] (i j : Fin n) (source target : α) :
    cube.signedPaths i j source target =
      edgeSign (cube.bits source) i * edgeSign (raise (cube.bits source) i) j *
      (((cube.edge i source).flatMap (cube.edge j)).count target : Int) := by
  unfold signedPaths
  have asConstant : (cube.edge i source).map
      (fun middle => edgeSign (cube.bits source) i * edgeSign (cube.bits middle) j *
        ((cube.edge j middle).count target : Int)) =
      (cube.edge i source).map
      (fun middle => edgeSign (cube.bits source) i * edgeSign (raise (cube.bits source) i) j *
        ((cube.edge j middle).count target : Int)) := by
    apply List.map_congr_left
    intro x hx
    rw [cube.target_bits _ _ _ hx]
  rw [asConstant, mul_sum_map, sum_natCast, List.count_flatMap]
  rfl

private theorem signedPaths_diagonal [BEq α] (i : Fin n) (source target : α) :
    cube.signedPaths i i source target = 0 := by
  rw [cube.signedPaths_eq_sign_mul, cube.path_diagonal]
  simp

private theorem signedPaths_skew [BEq α] (i j : Fin n) (source target : α) :
    cube.signedPaths i j source target = -cube.signedPaths j i source target := by
  by_cases h : i = j
  · subst j
    rw [cube.signedPaths_diagonal]
    rfl
  · rw [cube.signedPaths_eq_sign_mul, cube.signedPaths_eq_sign_mul]
    cases hi : cube.bits source i with
    | true =>
      rw [cube.disabled i source hi, cube.path_second_disabled j i source (Ne.symm h) hi]
      simp
    | false =>
      cases hj : cube.bits source j with
      | true =>
        rw [cube.path_second_disabled i j source h hj, cube.disabled j source hj]
        simp
      | false =>
        rw [(cube.paths_commute i j source).count_eq target,
          square_sign (cube.bits source) h hi hj, Int.neg_mul]

private theorem sum_map_add_int {ι : Type} (xs : List ι) (f g : ι → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih, Int.add_assoc, Int.add_left_comm]

private theorem sum_map_neg {ι : Type} (xs : List ι) (f : ι → Int) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih, Int.neg_add]

private def pairSumInt {ι : Type} (indices : List ι) (c : ι → ι → Int) : Int :=
  (indices.map fun i => (indices.map (c i)).sum).sum

private theorem pairSumInt_zero {ι : Type} (indices : List ι) (c : ι → ι → Int)
    (diag : ∀ i, c i i = 0) (skew : ∀ i j, c i j = -c j i) :
    pairSumInt indices c = 0 := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    have cross : (rest.map fun j => c j i).sum = -(rest.map (c i)).sum := by
      rw [← sum_map_neg]
      congr 1
      exact List.map_congr_left (fun j _ => skew j i)
    unfold pairSumInt at ih ⊢
    simp only [List.map_cons, List.sum_cons, diag, Int.zero_add]
    rw [sum_map_add_int, ih, cross]
    omega

/-- The coefficient of a basis target in the square, with both cube edge
signs included for each path. -/
def signedSquareCoefficient [BEq α] (source target : α) : Int :=
  pairSumInt (List.finRange n) (fun i j => cube.signedPaths i j source target)

/-- The signed cube differential squares to zero integrally as soon as its
unsigned saddle faces commute and its edges raise the specified bit. -/
theorem signed_differential_squared [BEq α] (source target : α) :
    cube.signedSquareCoefficient source target = 0 :=
  pairSumInt_zero _ _ (fun i => cube.signedPaths_diagonal i source target)
    (fun i j => cube.signedPaths_skew i j source target)

end CubeSteps

end Jones.Khovanov.CubeDifferential
