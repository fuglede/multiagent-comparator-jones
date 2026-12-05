import Proofs.SparseLaurent
import Init.Data.Rat.Lemmas
import Init.Grind

/-! Evaluation of a sparse Laurent polynomial at a nonzero rational. -/

namespace Jones.SparseLaurent

def evaluate (t : Rat) (p : Polynomial) : Rat :=
  (p.map fun (e, a) => (a : Rat) * t ^ e).sum

private def distinctKeys : List Int → List Int
  | [] => []
  | k :: ks =>
    let keys := distinctKeys ks
    if k ∈ keys then keys else k :: keys

private theorem mem_distinctKeys (k : Int) (ks : List Int) :
    k ∈ distinctKeys ks ↔ k ∈ ks := by
  induction ks generalizing k with
  | nil => simp [distinctKeys]
  | cons e es ih =>
    simp only [distinctKeys]
    by_cases h : e ∈ distinctKeys es
    · have he := (ih e).mp h
      simp only [h, ↓reduceIte, ih k, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ he) id⟩
    · simp [h, ih]

private theorem distinctKeys_nodup (ks : List Int) : (distinctKeys ks).Nodup := by
  induction ks with
  | nil => simp [distinctKeys]
  | cons k ks ih =>
    simp only [distinctKeys]
    split <;> simp_all

private theorem sum_add (keys : List Int) (f g : Int → Rat) :
    (keys.map fun e => f e + g e).sum = (keys.map f).sum + (keys.map g).sum := by
  induction keys with
  | nil => simp [Rat.add_zero]
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem sum_single (w : Int → Rat) (k : Int) (keys : List Int) (nd : keys.Nodup) :
    (keys.map fun e => if e = k then w e else 0).sum = if k ∈ keys then w k else 0 := by
  induction keys with
  | nil => simp
  | cons e es ih =>
    rw [List.nodup_cons] at nd
    simp only [List.map_cons, List.sum_cons, ih nd.2, List.mem_cons]
    by_cases h : e = k
    · subst e
      simp [nd.1, Rat.add_zero]
    · simp [h, Ne.symm h, Rat.zero_add]

/-- Evaluate by summing coefficients on any distinct list covering the stored exponents. -/
theorem evaluate_on_keys (t : Rat) (p : Polynomial) (keys : List Int)
    (nd : keys.Nodup) (cover : ∀ term ∈ p, term.1 ∈ keys) :
    evaluate t p = (keys.map fun e => (coefficient p e : Rat) * t ^ e).sum := by
  induction p with
  | nil =>
    simp only [evaluate, coefficient, List.map_nil, List.sum_nil, Rat.intCast_zero,
      Rat.zero_mul]
    clear nd cover
    induction keys with
    | nil => rfl
    | cons k ks ih => simp only [List.map_cons, List.sum_cons, Rat.zero_add, ← ih]
  | cons term p ih =>
    obtain ⟨k, a⟩ := term
    have mem : k ∈ keys := cover (k, a) (by simp)
    rw [show evaluate t ((k, a) :: p) = (a : Rat) * t ^ k + evaluate t p from rfl,
      ih (fun term h => cover term (by simp [h]))]
    simp only [coefficient, List.map_cons, List.sum_cons, Rat.intCast_add, Rat.add_mul]
    rw [sum_add]
    change (a : Rat) * t ^ k + _ =
      (keys.map fun e => ((if e = k then a else 0 : Int) : Rat) * t ^ e).sum + _
    have step (e : Int) : ((if e = k then a else 0 : Int) : Rat) * t ^ e =
        if e = k then (a : Rat) * t ^ e else 0 := by split <;> simp
    simp only [step, sum_single _ _ _ nd, mem, ↓reduceIte]

theorem evaluate_congr (t : Rat) {p q : Polynomial}
    (h : ∀ e, coefficient p e = coefficient q e) :
    evaluate t p = evaluate t q := by
  let keys := distinctKeys ((p ++ q).map Prod.fst)
  have covers (term : Int × Int) (ht : term ∈ p ++ q) : term.1 ∈ keys :=
    (mem_distinctKeys ..).2 (List.mem_map_of_mem ht)
  rw [evaluate_on_keys t p keys (distinctKeys_nodup _) (fun term ht => covers term (by simp [ht])),
    evaluate_on_keys t q keys (distinctKeys_nodup _) (fun term ht => covers term (by simp [ht]))]
  simp only [h]

private theorem evaluate_addTerm (t : Rat) (p : Polynomial) (d a : Int) :
    evaluate t (addTerm d a p) = evaluate t p + (a : Rat) * t ^ d := by
  calc
    _ = evaluate t ((d, a) :: p) := by
      apply evaluate_congr
      intro e
      rw [coefficient_addTerm]
      exact Int.add_comm ..
    _ = _ := Rat.add_comm ..

theorem evaluate_addShift (t : Rat) (ht : t ≠ 0) (p q : Polynomial) (d a : Int) :
    evaluate t (addShift p q d a) = evaluate t p + (a : Rat) * t ^ d * evaluate t q := by
  induction q generalizing p with
  | nil => simp [evaluate, addShift, Rat.add_zero]
  | cons term q ih =>
    obtain ⟨e, b⟩ := term
    change evaluate t (addShift (addTerm (e + d) (a * b) p) q d a) =
      evaluate t p + (a : Rat) * t ^ d * ((b : Rat) * t ^ e + evaluate t q)
    rw [ih, evaluate_addTerm, Rat.intCast_mul, Rat.zpow_add ht]
    grind

end Jones.SparseLaurent
