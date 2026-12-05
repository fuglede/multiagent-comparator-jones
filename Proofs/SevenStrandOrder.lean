import Proofs.DoubledTwoPassForm

/-! On six gaps, two passes through a common order can be put in
ascending order by distant commutations and cyclic shifts. -/

namespace Jones.DoubledTwoPass

private abbrev Order := List (Fin 6)

private def ordered : Order := List.finRange 6

private def pairOrder (i j : Fin 6) (order : Order) : Order :=
  order.filter fun k => decide (k = i ∨ k = j)

private def orderKey (order : Order) (i : Fin 5) : Bool :=
  (pairOrder i.castSucc i.succ order).head? == some i.castSucc

private def orderFromKey (key : Fin 5 → Bool) : Order :=
  (((List.finRange 5).filter fun i => !key i).reverse.map Fin.succ) ++ [0] ++
    ((List.finRange 5).filter key).map Fin.succ

private def rotateOrder (order : Order) : Order := order.drop 1 ++ order.take 1

private def normalizeOrder : Nat → Order → Order
  | 0, order => order
  | fuel+1, order =>
    if order = ordered then order
    else normalizeOrder fuel (orderFromKey (orderKey (rotateOrder order)))

private def bits (a b c d e : Bool) (i : Fin 5) : Bool :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e

private theorem order_certificates (key : Fin 5 → Bool) :
    (orderFromKey key).Perm ordered ∧ (∀ i, orderKey (orderFromKey key) i = key i) ∧
      normalizeOrder 15 (orderFromKey key) = ordered := by
  have covers : key = bits (key 0) (key 1) (key 2) (key 3) (key 4) := by
    funext i
    rcases (show ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by decide) i with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  have checks : ∀ a b c d e : Bool,
      (orderFromKey (bits a b c d e)).Perm ordered ∧
        (∀ i, orderKey (orderFromKey (bits a b c d e)) i = bits a b c d e i) ∧
        normalizeOrder 15 (orderFromKey (bits a b c d e)) = ordered := by decide +kernel
  rw [covers]
  exact checks _ _ _ _ _

private theorem pair_order_eq_or_reverse (order : Order) (cover : order.Perm ordered)
    (i j : Fin 6) (less : i.val < j.val) : pairOrder i j order = [i,j] ∨ pairOrder i j order = [j,i] := by
  have sorted : ∀ a b : Fin 6, a.val < b.val → pairOrder a b ordered = [a,b] := by decide +kernel
  have perm := cover.filter (fun k => decide (k = i ∨ k = j))
  change (pairOrder i j order).Perm (pairOrder i j ordered) at perm
  rw [sorted i j less] at perm
  generalize eq : pairOrder i j order = xs at perm ⊢
  have length := perm.length_eq
  rcases xs with _ | ⟨a, _ | ⟨b,rest⟩⟩
  · simp at length
  · simp at length
  · have empty : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons,List.length_nil] at length; omega)
    subst rest
    have first := perm.mem_iff.mp (List.mem_cons_self (a := a) (l := [b]))
    rcases (by simpa using first : a = i ∨ a = j) with rfl | rfl
    · have h := perm.cons_inv.eq_singleton
      exact .inl (by rw [h])
    · have h := (perm.trans (.swap _ _ [])).cons_inv.eq_singleton
      exact .inr (by rw [h])

private theorem pairOrder_comm (i j : Fin 6) (order : Order) :
    pairOrder i j order = pairOrder j i order := by
  apply List.filter_congr
  intro k _
  simp only [Bool.decide_or,Bool.or_comm]

private theorem same_key_same_traces (order other : Order) (cover : order.Perm ordered)
    (coverOther : other.Perm ordered) (key : ∀ i, orderKey order i = orderKey other i) :
    ∀ i j, ¬ Distant i j → pairOrder i j order = pairOrder i j other := by
  have eqIfAdjacent (i j : Fin 6) (adjacent : i.val+1 = j.val) : pairOrder i j order = pairOrder i j other := by
    let k : Fin 5 := ⟨i.val,by have := j.isLt; omega⟩
    have low : k.castSucc = i := rfl
    have high : k.succ = j := Fin.ext adjacent
    have same := key k
    unfold orderKey at same
    rw [low,high] at same
    have unequal : i ≠ j := by intro eq; rw [eq] at adjacent; omega
    rcases pair_order_eq_or_reverse order cover i j (by omega) with x | x <;>
      rcases pair_order_eq_or_reverse other coverOther i j (by omega) with y | y <;>
      simp [x,y,Ne.symm unequal] at same ⊢
  intro i j near
  by_cases same : i = j
  · subst j
    have sorted : ∀ a : Fin 6, pairOrder a a ordered = [a] := by decide +kernel
    have one := cover.filter (fun k => decide (k = i ∨ k = i))
    have otherOne := coverOther.filter (fun k => decide (k = i ∨ k = i))
    change (pairOrder i i order).Perm (pairOrder i i ordered) at one
    change (pairOrder i i other).Perm (pairOrder i i ordered) at otherOne
    rw [sorted] at one otherOne
    exact one.eq_singleton.trans otherOne.eq_singleton.symm
  · have neq : i.val ≠ j.val := fun h => same (Fin.ext h)
    unfold Distant at near
    have adj : i.val+1 = j.val ∨ j.val+1 = i.val := by omega
    rcases adj with forward | backward
    · exact eqIfAdjacent i j forward
    · rw [pairOrder_comm i j order,pairOrder_comm i j other]
      exact eqIfAdjacent j i backward

private def passes (order : Order) (first second : Fin 6 → Sign) : BraidWord 6 :=
  signedPass order first ++ signedPass order second

private theorem reorder (order : Order) (first second : Fin 6 → Sign) (cover : order.Perm ordered) :
    (passes (orderFromKey (orderKey order)) first second).Perm (passes order first second) ∧
      MarkovEquivalent ⟨6,passes order first second⟩ ⟨6,passes (orderFromKey (orderKey order)) first second⟩ := by
  have ⟨coverOther,key,_⟩ := order_certificates (orderKey order)
  have permutation := coverOther.trans cover.symm
  exact ⟨(permutation.map _).append (permutation.map _),
    (two_pass_equiv_of_order_traces _ _ first second
      (same_key_same_traces order _ cover coverOther (fun i => (key i).symm))).markov⟩

private theorem rotate (i : Fin 6) (tail : Order) (fresh : i ∉ tail) (first second : Fin 6 → Sign) :
    ∃ first' second', (passes (tail ++ [i]) first' second').Perm (passes (i::tail) first second) ∧
      MarkovEquivalent ⟨6,passes (i::tail) first second⟩ ⟨6,passes (tail ++ [i]) first' second'⟩ := by
  let first' := fun j => if j = i then second i else first j
  let second' := fun j => if j = i then first i else second j
  let c : Crossing 6 := ⟨i,first i⟩
  let d : Crossing 6 := ⟨i,second i⟩
  let rest := signedPass tail first ++ d :: signedPass tail second
  have old : passes (i::tail) first second = [c] ++ rest := rfl
  have keepFirst : signedPass tail first' = signedPass tail first := by
    apply List.map_congr_left
    intro j hj
    have ne : j ≠ i := fun e => fresh (e ▸ hj)
    simp [first',ne]
  have keepSecond : signedPass tail second' = signedPass tail second := by
    apply List.map_congr_left
    intro j hj
    have ne : j ≠ i := fun e => fresh (e ▸ hj)
    simp [second',ne]
  have movedFirst : signedPass (tail ++ [i]) first' = signedPass tail first ++ [d] := by
    rw [show signedPass (tail ++ [i]) first' = signedPass tail first' ++ [⟨i,first' i⟩] by simp [signedPass],
      keepFirst]
    simp [first',d]
  have movedSecond : signedPass (tail ++ [i]) second' = signedPass tail second ++ [c] := by
    rw [show signedPass (tail ++ [i]) second' = signedPass tail second' ++ [⟨i,second' i⟩] by simp [signedPass],
      keepSecond]
    simp [second',c]
  have moved : passes (tail ++ [i]) first' second' = rest ++ [c] := by
    unfold passes
    rw [movedFirst,movedSecond]
    simp [rest,List.append_assoc]
  exact ⟨first',second',by rw [old,moved]; exact List.perm_append_comm,
    by rw [old,moved]; exact .step (.cycle [c] rest)⟩

private theorem signed_normalizeOrder (fuel : Nat) (order : Order) (cover : order.Perm ordered)
    (first second : Fin 6 → Sign) :
    ∃ first' second', (passes (normalizeOrder fuel order) first' second').Perm (passes order first second) ∧
      MarkovEquivalent ⟨6,passes order first second⟩ ⟨6,passes (normalizeOrder fuel order) first' second'⟩ := by
  induction fuel generalizing order first second with
  | zero => exact ⟨first,second,.refl _, .refl _⟩
  | succ fuel ih =>
    by_cases already : order = ordered
    · simp [normalizeOrder,already]
      exact ⟨first,second,.refl _, .refl _⟩
    · cases order with
      | nil => have size := cover.length_eq; simp [ordered] at size
      | cons i tail =>
        have distinct := cover.nodup_iff.mpr (List.nodup_finRange 6)
        have rotatedCover : (tail ++ [i]).Perm ordered :=
          ((List.perm_append_comm (l₁ := tail) (l₂ := [i]))).trans cover
        obtain ⟨newFirst,newSecond,rotation,rotateMove⟩ := rotate i tail (List.nodup_cons.mp distinct).1 first second
        obtain ⟨grouping,groupMove⟩ := reorder (tail ++ [i]) newFirst newSecond rotatedCover
        have nextCover := (order_certificates (orderKey (tail ++ [i]))).1
        obtain ⟨lastFirst,lastSecond,rest,restMove⟩ := ih _ nextCover newFirst newSecond
        simpa [normalizeOrder,already,rotateOrder] using
          (show ∃ a b, (passes (normalizeOrder fuel (orderFromKey (orderKey (tail ++ [i])))) a b).Perm
                (passes (i::tail) first second) ∧
              MarkovEquivalent ⟨6,passes (i::tail) first second⟩
                ⟨6,passes (normalizeOrder fuel (orderFromKey (orderKey (tail ++ [i])))) a b⟩ from
            ⟨lastFirst,lastSecond,rest.trans (grouping.trans rotation),rotateMove.trans (groupMove.trans restMove)⟩)

/-- On six gaps, common-order passes admit an ascending representative
with the same signed crossings. The only finite check concerns the
32 orientations of the five adjacent generator pairs. -/
theorem ascending_two_pass (order : Order) (first second : Fin 6 → Sign)
    (cover : order.Perm (List.finRange 6)) :
    ∃ first' second',
      (signedPass (List.finRange 6) first' ++ signedPass (List.finRange 6) second').Perm
        (signedPass order first ++ signedPass order second) ∧
      MarkovEquivalent ⟨6,signedPass order first ++ signedPass order second⟩
        ⟨6,signedPass (List.finRange 6) first' ++ signedPass (List.finRange 6) second'⟩ := by
  obtain ⟨grouping,move⟩ := reorder order first second cover
  obtain ⟨smallCover,_,sorted⟩ := order_certificates (orderKey order)
  obtain ⟨first',second',after,afterMove⟩ := signed_normalizeOrder 15 _ smallCover first second
  rw [sorted] at after afterMove
  exact ⟨first',second',after.trans grouping,move.trans afterMove⟩

end Jones.DoubledTwoPass
