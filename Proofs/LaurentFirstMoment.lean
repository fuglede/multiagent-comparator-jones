import Proofs.SparseLaurent

/-! Value and first moment at one of finite Laurent coefficient functions. -/

namespace Jones.SparseLaurent

private def weighted (w : Int → Int) (p : Polynomial) : Int :=
  (p.map fun (e,a) => w e * a).sum

private theorem sum_add (keys : List Int) (f g : Int → Int) :
    (keys.map fun e => f e + g e).sum = (keys.map f).sum + (keys.map g).sum := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_at (keys : List Int) (w : Int → Int) (d : Int) (nd : keys.Nodup) :
    (keys.map fun e => if e = d then w e else 0).sum = if d ∈ keys then w d else 0 := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨absent,tailNodup⟩ := List.nodup_cons.mp nd
    by_cases h : d = k
    · subst k
      simp [ih tailNodup,absent]
    · simp [ih tailNodup,h,Ne.symm h]

private theorem weighted_on (w : Int → Int) (p : Polynomial) (keys : List Int)
    (nd : keys.Nodup) (cover : ∀ t ∈ p, t.1 ∈ keys) :
    weighted w p = (keys.map fun e => w e * coefficient p e).sum := by
  induction p with
  | nil =>
    simp only [weighted,coefficient,List.map_nil,List.sum_nil,Int.mul_zero]
    clear nd cover
    induction keys with
    | nil => rfl
    | cons k ks ih => simp only [List.map_cons,List.sum_cons,Int.zero_add,← ih]
  | cons term p ih =>
    obtain ⟨d,a⟩ := term
    have mem : d ∈ keys := cover (d,a) List.mem_cons_self
    change w d * a + weighted w p = _
    rw [ih (fun t ht => cover t (List.mem_cons_of_mem _ ht))]
    simp only [coefficient,List.map_cons,List.sum_cons,Int.mul_add]
    rw [sum_add]
    have split (e : Int) : w e * (if e = d then a else 0) = if e = d then w e * a else 0 := by
      by_cases h : e = d <;> simp [h]
    simp only [split,sum_at _ _ _ nd,mem,ite_true]

private theorem nodup_eraseDups (keys : List Int) : keys.eraseDups.Nodup := by
  cases keys with
  | nil => simp
  | cons d keys =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,nodup_eraseDups _⟩
termination_by keys.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem weighted_congr (w : Int → Int) {p q : Polynomial}
    (h : coefficient p = coefficient q) : weighted w p = weighted w q := by
  let keys := ((p ++ q).map Prod.fst).eraseDups
  have cover (t : Int × Int) (member : t ∈ p ++ q) : t.1 ∈ keys :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem member)
  rw [weighted_on w p keys (nodup_eraseDups _) (fun t ht => cover t (List.mem_append_left _ ht)),
    weighted_on w q keys (nodup_eraseDups _) (fun t ht => cover t (List.mem_append_right _ ht)),h]

/-- Sum of the coefficients, which evaluates the Laurent polynomial at one. -/
def atOne (p : Polynomial) : Int := weighted (fun _ => 1) p

/-- Sum of exponent times coefficient, the first derivative at one. -/
def firstMoment (p : Polynomial) : Int := weighted id p

theorem atOne_congr {p q : Polynomial} (h : coefficient p = coefficient q) :
    atOne p = atOne q := weighted_congr _ h

theorem firstMoment_congr {p q : Polynomial} (h : coefficient p = coefficient q) :
    firstMoment p = firstMoment q := weighted_congr _ h

@[simp] theorem atOne_nil : atOne [] = 0 := rfl
@[simp] theorem firstMoment_nil : firstMoment [] = 0 := rfl
@[simp] theorem atOne_single (e a : Int) : atOne [(e,a)] = a := by
  simp [atOne,weighted]
@[simp] theorem firstMoment_single (e a : Int) : firstMoment [(e,a)] = e*a := by
  simp [firstMoment,weighted]

private theorem weighted_addTerm (w : Int → Int) (p : Polynomial) (e a : Int) :
    weighted w (addTerm e a p) = weighted w p + w e * a := by
  have same : coefficient (addTerm e a p) = coefficient ((e,a) :: p) := by
    funext d
    rw [coefficient_addTerm]
    exact Int.add_comm ..
  rw [weighted_congr w same]
  exact Int.add_comm ..

theorem atOne_addShift (p q : Polynomial) (shift scale : Int) :
    atOne (addShift p q shift scale) = atOne p + scale * atOne q := by
  induction q generalizing p with
  | nil => simp [addShift]
  | cons term q ih =>
    obtain ⟨e,a⟩ := term
    change atOne (addShift (addTerm (e+shift) (scale*a) p) q shift scale) =
      atOne p + scale * (1*a + atOne q)
    simp only [Int.one_mul]
    have mono : atOne (addTerm (e+shift) (scale*a) p) = atOne p + scale*a := by
      simpa only [atOne,Int.one_mul] using weighted_addTerm (fun _ => 1) p (e+shift) (scale*a)
    rw [ih,mono,Int.mul_add,Int.add_assoc]

theorem firstMoment_addShift (p q : Polynomial) (shift scale : Int) :
    firstMoment (addShift p q shift scale) =
      firstMoment p + scale * (firstMoment q + shift * atOne q) := by
  induction q generalizing p with
  | nil => simp [addShift]
  | cons term q ih =>
    obtain ⟨e,a⟩ := term
    change firstMoment (addShift (addTerm (e+shift) (scale*a) p) q shift scale) =
      firstMoment p + scale * (e*a + firstMoment q + shift * (1*a + atOne q))
    simp only [Int.one_mul]
    have mono : firstMoment (addTerm (e+shift) (scale*a) p) =
        firstMoment p + (e+shift)*(scale*a) := weighted_addTerm id p _ _
    rw [ih,mono]
    simp only [Int.add_mul,Int.mul_add,Int.mul_left_comm]
    omega

theorem atOne_timesLoop (p : Polynomial) : atOne (timesLoop p) = -2 * atOne p := by
  simp only [timesLoop,atOne_addShift,atOne_nil,Int.zero_add,Int.neg_mul,Int.one_mul]
  omega

theorem firstMoment_timesLoop (p : Polynomial) : firstMoment (timesLoop p) = -2 * firstMoment p := by
  simp only [timesLoop,firstMoment_addShift,firstMoment_nil,Int.zero_add,Int.neg_mul,Int.one_mul]
  omega

end Jones.SparseLaurent
