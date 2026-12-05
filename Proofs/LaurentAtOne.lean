import Proofs.SparseLaurent

/-!
# Integral Laurent evaluation and derivative at one
-/

namespace Jones.SparseLaurent

def weightedSum (p : Polynomial) (w : Int → Int) : Int :=
  (p.map fun (e,a) => a * w e).sum

private theorem sum_add (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_eq_weight (xs : List Int) (d k : Int) (nd : xs.Nodup) :
    (xs.map fun e => if e = d then k else 0).sum = if d ∈ xs then k else 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    simp only [List.map_cons, List.sum_cons, ih nd.2, List.mem_cons]
    by_cases h : x = d
    · subst x
      simp [nd.1]
    · simp [h, Ne.symm h]

private theorem weightedSum_on_keys (p : Polynomial) (w : Int → Int) (keys : List Int)
    (nd : keys.Nodup) (cover : ∀ term ∈ p, term.1 ∈ keys) :
    weightedSum p w = (keys.map fun e => coefficient p e * w e).sum := by
  induction p with
  | nil =>
    simp only [weightedSum, coefficient, List.map_nil, List.sum_nil, Int.zero_mul]
    clear nd cover
    induction keys with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.zero_add, ← ih]
  | cons term p ih =>
    obtain ⟨d,a⟩ := term
    have mem : d ∈ keys := cover (d,a) (by simp)
    rw [show weightedSum ((d,a) :: p) w = a * w d + weightedSum p w from rfl,
      ih (fun term h => cover term (by simp [h]))]
    have step (e : Int) : coefficient ((d,a) :: p) e * w e =
        (if e = d then a * w d else 0) + coefficient p e * w e := by
      change ((if e = d then a else 0) + coefficient p e)*w e = _
      by_cases h : e = d
      · subst e
        simp [Int.add_mul]
      · simp [h]
    simp only [step, sum_add, sum_eq_weight _ _ _ nd, mem, ite_true]

/-- Every weighted sum depends only on the Laurent coefficients, even
if the term list contains repeated or canceling degrees. -/
theorem weightedSum_congr {p q : Polynomial} (h : coefficient p = coefficient q) (w : Int → Int) :
    weightedSum p w = weightedSum q w := by
  let keys := ((p ++ q).map Prod.fst).eraseDups
  have covers (term : Int × Int) (ht : term ∈ p ++ q) : term.1 ∈ keys :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem ht)
  rw [weightedSum_on_keys p w keys (nodup_eraseDups _) (fun term ht => covers term (List.mem_append_left _ ht)),
    weightedSum_on_keys q w keys (nodup_eraseDups _) (fun term ht => covers term (List.mem_append_right _ ht)), h]

private theorem weightedSum_addTerm (p : Polynomial) (d a : Int) (w : Int → Int) :
    weightedSum (addTerm d a p) w = weightedSum p w + a * w d := by
  have coeff : coefficient (addTerm d a p) = coefficient ((d,a) :: p) := by
    funext e
    rw [coefficient_addTerm]
    exact Int.add_comm _ _
  rw [weightedSum_congr coeff]
  exact Int.add_comm _ _

theorem weightedSum_addShift (p q : Polynomial) (d a : Int) (w : Int → Int) :
    weightedSum (addShift p q d a) w =
      weightedSum p w + a * weightedSum q (fun k => w (k+d)) := by
  induction q generalizing p with
  | nil => simp [weightedSum, addShift]
  | cons term q ih =>
    obtain ⟨k,b⟩ := term
    change weightedSum (addShift (addTerm (k+d) (a*b) p) q d a) w =
      weightedSum p w + a * (b * w (k+d) + weightedSum q (fun j => w (j+d)))
    rw [ih, weightedSum_addTerm, Int.mul_add, Int.mul_assoc]
    omega

/-- The value at one is the sum of Laurent coefficients. -/
def valueAtOne (p : Polynomial) : Int := weightedSum p (fun _ => 1)

/-- The first derivative at one is the first moment of Laurent coefficients. -/
def firstMoment (p : Polynomial) : Int := weightedSum p id

theorem valueAtOne_addShift (p q : Polynomial) (d a : Int) :
    valueAtOne (addShift p q d a) = valueAtOne p + a * valueAtOne q :=
  weightedSum_addShift p q d a (fun _ => 1)

theorem firstMoment_addShift (p q : Polynomial) (d a : Int) :
    firstMoment (addShift p q d a) = firstMoment p + a * (firstMoment q + d * valueAtOne q) := by
  unfold firstMoment
  rw [weightedSum_addShift]
  have shift : weightedSum q (fun k => id (k+d)) = weightedSum q id + d * valueAtOne q := by
    induction q with
    | nil => simp [weightedSum,valueAtOne]
    | cons term q ih =>
      obtain ⟨k,b⟩ := term
      change b*(k+d) + weightedSum q (fun k => id (k+d)) =
        b*k + weightedSum q id + d*(b*1 + valueAtOne q)
      rw [ih, Int.mul_add, Int.mul_add d, Int.mul_one, Int.mul_comm b d]
      omega
  rw [shift]

@[simp] theorem valueAtOne_nil : valueAtOne [] = 0 := rfl
@[simp] theorem firstMoment_nil : firstMoment [] = 0 := rfl

theorem valueAtOne_loopPolynomial (m : Nat) : valueAtOne (loopPolynomial m) = (-2 : Int)^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change valueAtOne (timesLoop (loopPolynomial m)) = _
    rw [timesLoop, valueAtOne_addShift, valueAtOne_addShift, valueAtOne_nil, Int.pow_succ, ih]
    omega

def reflectDegrees (p : Polynomial) : Polynomial := p.map fun (e,a) => (-e,a)

theorem coefficient_reflectDegrees (p : Polynomial) (e : Int) :
    coefficient (reflectDegrees p) e = coefficient p (-e) := by
  unfold reflectDegrees coefficient
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨d,a⟩ _
  simp only [show e = -d ↔ -e = d by omega]

theorem firstMoment_reflectDegrees (p : Polynomial) : firstMoment (reflectDegrees p) = -firstMoment p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨d,a⟩ := term
    change a * -d + firstMoment (reflectDegrees p) = -(a*d + firstMoment p)
    rw [ih, Int.mul_neg, Int.neg_add]

end Jones.SparseLaurent
