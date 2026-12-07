import Proofs.ExactJonesEvaluator

/-! Validity and local update laws for the exact evaluator's arrays. -/

namespace Jones.ExactEvaluator

/-- The array stores a fixed-point-free involution on the boundary endpoints. -/
structure MatchingValid (n : Nat) (m : Matching) : Prop where
  size_eq : m.size = 2*n
  partner_lt (i : Nat) (hi : i < 2*n) : m[i]! < 2*n
  partner_ne (i : Nat) (hi : i < 2*n) : m[i]! ≠ i
  partner_partner (i : Nat) (hi : i < 2*n) : m[m[i]!]! = i

@[simp] theorem identityMatching_size (n : Nat) : (identityMatching n).size = 2*n := by
  simp [identityMatching]
  omega

theorem identityMatching_get (n i : Nat) (hi : i < 2*n) :
    (identityMatching n)[i]! = if i < n then i+n else i-n := by
  rw [getElem!_pos _ _ (by simpa using hi)]
  unfold identityMatching
  split
  next h => rw [Array.getElem_append_left (by simpa using h)]; simp
  next h => rw [Array.getElem_append_right (by simpa using Nat.le_of_not_gt h)]; simp

theorem identityMatching_valid (n : Nat) : MatchingValid n (identityMatching n) := by
  refine ⟨identityMatching_size n, ?_, ?_, ?_⟩
  · intro i hi
    rw [identityMatching_get n i hi]
    split <;> omega
  · intro i hi
    rw [identityMatching_get n i hi]
    split <;> omega
  · intro i hi
    rw [identityMatching_get n _ (by rw [identityMatching_get n i hi]; split <;> omega),
      identityMatching_get n i hi]
    split <;> split <;> omega

theorem addCup_loop (m : Matching) (n i : Nat) :
    (addCup m n i).2 = decide (m[n+i]! = n+i+1) := by
  by_cases h : m[n+i]! = n+i+1 <;> simp [addCup,h]

theorem addCup_eq_self (m : Matching) (n i : Nat) (h : m[n+i]! = n+i+1) :
    (addCup m n i).1 = m := by
  simp [addCup,h]

@[simp] theorem addCup_size (m : Matching) (n i : Nat) : (addCup m n i).1.size = m.size := by
  by_cases h : m[n+i]! = n+i+1 <;> simp [addCup,h]

private theorem get_set (m : Matching) (k v j : Nat) (hk : k < m.size) :
    (m.set! k v)[j]! = if j = k then v else m[j]! := by
  by_cases h : j = k
  · subst j
    rw [Array.getElem!_set!_self _ _ _ hk, ite_eq_left rfl]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h), ite_eq_right h]

/-- The four changed partner entries when the cap joins distinct pairs. -/
theorem addCup_get (h : MatchingValid n m) (hi : i+1 < n) (noLoop : m[n+i]! ≠ n+i+1)
    (j : Nat) :
    let a := n+i
    let b := a+1
    let p := m[a]!
    let q := m[b]!
    (addCup m n i).1[j]! =
      if j = b then a else if j = a then b else if j = q then p else if j = p then q else m[j]! := by
  let a := n+i
  let b := a+1
  let p := m[a]!
  let q := m[b]!
  have ha : a < 2*n := by dsimp [a]; omega
  have hb : b < 2*n := by dsimp [a,b]; omega
  have hp : p < m.size := by rw [h.size_eq]; exact h.partner_lt a ha
  have hq : q < m.size := by rw [h.size_eq]; exact h.partner_lt b hb
  change (addCup m n i).1[j]! =
    if j = b then a else if j = a then b else if j = q then p else if j = p then q else m[j]!
  have step : (addCup m n i).1 = (((m.set! p q).set! q p).set! a b).set! b a := by
    simp [addCup,a,b,p,q,noLoop]
  rw [step, get_set _ _ _ _ (by simpa only [Array.size_set!,h.size_eq] using hb),
    get_set _ _ _ _ (by simpa only [Array.size_set!,h.size_eq] using ha),
    get_set _ _ _ _ (by simpa only [Array.size_set!] using hq), get_set _ _ _ _ hp]

/-- A valid partner array remains valid after every admissible cap. -/
theorem addCup_valid (h : MatchingValid n m) (hi : i+1 < n) :
    MatchingValid n (addCup m n i).1 := by
  by_cases loop : m[n+i]! = n+i+1
  · rwa [addCup_eq_self m n i loop]
  let a := n+i
  let b := a+1
  let p := m[a]!
  let q := m[b]!
  have ha : a < 2*n := by dsimp [a]; omega
  have hb : b < 2*n := by dsimp [a,b]; omega
  have hp : p < 2*n := h.partner_lt a ha
  have hq : q < 2*n := h.partner_lt b hb
  have ab : a ≠ b := by dsimp [b]; omega
  have pa : p ≠ a := h.partner_ne a ha
  have pb : p ≠ b := loop
  have qa : q ≠ a := by
    intro eq
    have inv : m[q]! = b := h.partner_partner b hb
    rw [eq] at inv
    exact pb inv
  have qb : q ≠ b := h.partner_ne b hb
  have pq : p ≠ q := by
    intro eq
    apply ab
    calc
      a = m[p]! := (h.partner_partner a ha).symm
      _ = m[q]! := by rw [eq]
      _ = b := h.partner_partner b hb
  have partner (j : Nat) : (addCup m n i).1[j]! =
      if j = b then a else if j = a then b else if j = q then p else if j = p then q else m[j]! :=
    addCup_get h hi loop j
  refine ⟨by rw [addCup_size,h.size_eq], ?_, ?_, ?_⟩
  · intro j hj
    rw [partner]
    have unchanged := h.partner_lt j hj
    repeat' first | assumption | split
  · intro j hj
    rw [partner]
    by_cases ja : j = a
    · simp [ja,ab,ab.symm]
    by_cases jb : j = b
    · simp [jb,ab]
    by_cases jp : j = p
    · simp [jp,pa,pb,pq,pq.symm]
    by_cases jq : j = q
    · simp [jq,qa,qb,pq]
    simpa [ja,jb,jp,jq] using h.partner_ne j hj
  · intro j hj
    by_cases ja : j = a
    · simp [ja,partner]
    by_cases jb : j = b
    · simp [jb,partner]
    by_cases jp : j = p
    · simp [jp,partner,pa,pb,qa,qb,pq]
    by_cases jq : j = q
    · simp [jq,partner,pa,pb,qa,qb,pq]
    have off_a : m[j]! ≠ a := by
      intro eq
      have inv := h.partner_partner j hj
      rw [eq] at inv
      exact jp inv.symm
    have off_b : m[j]! ≠ b := by
      intro eq
      have inv := h.partner_partner j hj
      rw [eq] at inv
      exact jq inv.symm
    have off_p : m[j]! ≠ p := by
      intro eq
      exact ja ((eq ▸ h.partner_partner j hj).symm.trans (h.partner_partner a ha))
    have off_q : m[j]! ≠ q := by
      intro eq
      exact jb ((eq ▸ h.partner_partner j hj).symm.trans (h.partner_partner b hb))
    have same : (addCup m n i).1[j]! = m[j]! := by simp [partner,ja,jb,jp,jq]
    rw [same]
    simpa [partner,off_a,off_b,off_p,off_q] using h.partner_partner j hj

end Jones.ExactEvaluator
