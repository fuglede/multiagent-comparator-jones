import Proofs.ExactJonesMatchingDiagram

/-! Decompose a cap-cup update into its affected matching pairs. -/

namespace Jones.ExactEvaluator

/-- The matching pairs untouched by the cap. -/
def capRest (n : Nat) (m : Matching) (a b : Nat) : List (List Nat) :=
  (pairRows n m).filter fun c => a ∉ c ∧ b ∉ c

@[simp] theorem mem_capRest (n : Nat) (m : Matching) (a b : Nat) (c : List Nat) :
    c ∈ capRest n m a b ↔ c ∈ pairRows n m ∧ a ∉ c ∧ b ∉ c := by
  simp [capRest]

/-- A cap on an existing pair affects just that pair. -/
theorem pairRows_split_loop (h : MatchingValid n m) (ha : a < 2*n) (loop : m[a]! = b) :
    (pairRows n m).Perm (canonicalPair a b :: capRest n m a b) := by
  have hit : canonicalPair a b ∈ pairRows n m := by simpa [loop] using canonicalPair_mem h ha
  have inv : m[b]! = a := by simpa [← loop] using h.partner_partner a ha
  have same : canonicalPair b a = canonicalPair a b := by simp [canonicalPair,Nat.min_comm,Nat.max_comm]
  have restNodup : (capRest n m a b).Nodup := (pairRows_nodup n m).filter _
  apply (List.perm_ext_iff_of_nodup (pairRows_nodup n m) (List.nodup_cons.mpr ⟨by simp,restNodup⟩)).mpr
  intro c
  simp only [List.mem_cons,mem_capRest]
  constructor
  · intro hc
    by_cases has_a : a ∈ c
    · exact .inl (by rw [canonicalPair_of_mem h hc has_a,loop])
    by_cases has_b : b ∈ c
    · exact .inl (by rw [canonicalPair_of_mem h hc has_b,inv,same])
    exact .inr ⟨hc,has_a,has_b⟩
  · rintro (rfl | ⟨hc,_,_⟩)
    · exact hit
    · exact hc

/-- When the cap joins distinct pairs, it joins their old partners and inserts the new cup. -/
theorem pairRows_split_splice (h : MatchingValid n m) (hi : i+1 < n) (noLoop : m[n+i]! ≠ n+i+1) :
    let a := n+i
    let b := a+1
    let p := m[a]!
    let q := m[b]!
    let rest := capRest n m a b
    (pairRows n m).Perm (canonicalPair a p :: canonicalPair b q :: rest) ∧
      (pairRows n (addCup m n i).1).Perm (canonicalPair a b :: canonicalPair p q :: rest) := by
  let a := n+i
  let b := a+1
  let p := m[a]!
  let q := m[b]!
  let rest := capRest n m a b
  let target := (addCup m n i).1
  have ha : a < 2*n := by dsimp [a]; omega
  have hb : b < 2*n := by dsimp [a,b]; omega
  have hp : p < 2*n := h.partner_lt a ha
  have inv_p : m[p]! = a := h.partner_partner a ha
  have inv_q : m[q]! = b := h.partner_partner b hb
  have ab : a ≠ b := by dsimp [b]; omega
  have pa : p ≠ a := h.partner_ne a ha
  have pb : p ≠ b := noLoop
  have qa : q ≠ a := by
    intro eq
    rw [eq] at inv_q
    exact pb inv_q
  have qb : q ≠ b := h.partner_ne b hb
  have pq : p ≠ q := by
    intro eq
    rw [eq,inv_q] at inv_p
    exact ab inv_p.symm
  have partner (j : Nat) : target[j]! =
      if j = b then a else if j = a then b else if j = q then p else if j = p then q else m[j]! :=
    addCup_get h hi noLoop j
  have targetValid : MatchingValid n target := addCup_valid h hi
  have restNodup : rest.Nodup := (pairRows_nodup n m).filter _
  have targetA : target[a]! = b := by simp [partner,ab]
  have targetP : target[p]! = q := by simp [partner,pa,pb,pq]
  have off_current (c : List Nat) (hc : c ∈ rest) : p ∉ c ∧ q ∉ c := by
    obtain ⟨hm,off_a,off_b⟩ := (mem_capRest _ _ _ _ _).mp hc
    constructor
    · intro hit
      apply off_a
      rw [canonicalPair_of_mem h hm hit,inv_p]
      simp
    · intro hit
      apply off_b
      rw [canonicalPair_of_mem h hm hit,inv_q]
      simp
  have old_hit_a : canonicalPair a p ∈ pairRows n m := canonicalPair_mem h ha
  have old_hit_b : canonicalPair b q ∈ pairRows n m := canonicalPair_mem h hb
  have target_hit_a : canonicalPair a b ∈ pairRows n target := by
    simpa [targetA] using canonicalPair_mem targetValid ha
  have target_hit_p : canonicalPair p q ∈ pairRows n target := by
    simpa [targetP] using canonicalPair_mem targetValid (i := p) hp
  constructor
  · apply (List.perm_ext_iff_of_nodup (pairRows_nodup n m) ?_).mpr
    · intro c
      simp only [List.mem_cons]
      constructor
      · intro hc
        by_cases hit_a : a ∈ c
        · exact .inl (canonicalPair_of_mem h hc hit_a)
        by_cases hit_b : b ∈ c
        · exact .inr (.inl (canonicalPair_of_mem h hc hit_b))
        exact .inr (.inr ((mem_capRest _ _ _ _ _).mpr ⟨hc,hit_a,hit_b⟩))
      · rintro (rfl | rfl | hc)
        · exact old_hit_a
        · exact old_hit_b
        · exact ((mem_capRest _ _ _ _ _).mp hc).1
    · rw [List.nodup_cons,List.nodup_cons]
      refine ⟨?_,?_,restNodup⟩
      · intro hc
        rcases List.mem_cons.mp hc with eq | hc
        · have hit : a ∈ canonicalPair b q := eq ▸ (mem_canonicalPair a p a).mpr (.inl rfl)
          exact (mem_canonicalPair _ _ _).mp hit |>.elim ab qa.symm
        · exact ((mem_capRest _ _ _ _ _).mp hc).2.1 (by simp)
      · intro hc
        exact ((mem_capRest _ _ _ _ _).mp hc).2.2 (by simp)
  · apply (List.perm_ext_iff_of_nodup (pairRows_nodup n target) ?_).mpr
    · intro c
      simp only [List.mem_cons]
      constructor
      · intro hc
        by_cases hit_a : a ∈ c
        · exact .inl (by rw [canonicalPair_of_mem targetValid hc hit_a,targetA])
        by_cases hit_b : b ∈ c
        · have same := canonicalPair_of_mem targetValid target_hit_a (i := b) (by simp)
          exact .inl ((canonicalPair_of_mem targetValid hc hit_b).trans same.symm)
        by_cases hit_p : p ∈ c
        · exact .inr (.inl (by rw [canonicalPair_of_mem targetValid hc hit_p,targetP]))
        by_cases hit_q : q ∈ c
        · have same := canonicalPair_of_mem targetValid target_hit_p (i := q) (by simp)
          exact .inr (.inl ((canonicalPair_of_mem targetValid hc hit_q).trans same.symm))
        obtain ⟨j,hj,hsmall,eq⟩ := (pairRows_mem _ _ _).mp hc
        have jmem : j ∈ c := by rw [eq]; simp
        have apart (k : Nat) (hk : k ∉ c) : j ≠ k := fun he => hk (he ▸ jmem)
        have unchanged : target[j]! = m[j]! := by
          simp [partner,apart a hit_a,apart b hit_b,apart p hit_p,apart q hit_q]
        exact .inr (.inr ((mem_capRest _ _ _ _ _).mpr
          ⟨(pairRows_mem _ _ _).mpr ⟨j,hj,unchanged ▸ hsmall,unchanged ▸ eq⟩,hit_a,hit_b⟩))
      · rintro (rfl | rfl | hc)
        · exact target_hit_a
        · exact target_hit_p
        · have ⟨_,no_a,no_b⟩ := (mem_capRest _ _ _ _ _).mp hc
          have ⟨no_p,no_q⟩ := off_current c hc
          obtain ⟨j,hj,hsmall,eq⟩ := (pairRows_mem _ _ _).mp ((mem_capRest _ _ _ _ _).mp hc).1
          have jmem : j ∈ c := by rw [eq]; simp
          have apart (k : Nat) (hk : k ∉ c) : j ≠ k := fun he => hk (he ▸ jmem)
          have unchanged : target[j]! = m[j]! := by
            simp [partner,apart a no_a,apart b no_b,apart p no_p,apart q no_q]
          exact (pairRows_mem _ _ _).mpr ⟨j,hj,unchanged.symm ▸ hsmall,unchanged.symm ▸ eq⟩
    · rw [List.nodup_cons,List.nodup_cons]
      refine ⟨?_,?_,restNodup⟩
      · intro hc
        rcases List.mem_cons.mp hc with eq | hc
        · have hit : a ∈ canonicalPair p q := eq ▸ (mem_canonicalPair a b a).mpr (.inl rfl)
          exact (mem_canonicalPair _ _ _).mp hit |>.elim pa.symm qa.symm
        · exact ((mem_capRest _ _ _ _ _).mp hc).2.1 (by simp)
      · intro hc
        exact (off_current (canonicalPair p q) hc).1 ((mem_canonicalPair _ _ _).mpr (.inl rfl))

end Jones.ExactEvaluator
