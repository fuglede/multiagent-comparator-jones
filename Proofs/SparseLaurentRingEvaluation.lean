import Proofs.SparseLaurentEvaluation
import Proofs.FiniteRingSum

/-! Evaluation of an integer Laurent polynomial in a commutative ring. -/

namespace Jones.SparseLaurent

open Lean.Grind FiniteRingSum
attribute [local instance] Lean.Grind.Ring.intCast

def weightedEval [CommRing K] (weight : Int → K) (p : Polynomial) : K :=
  sumOver p (fun (e, c) => Int.cast c * weight e)

private theorem weightedEval_on_keys [CommRing K] (weight : Int → K) (p : Polynomial)
    (keys : List Int) (distinct : keys.Nodup) (cover : ∀ term ∈ p, term.1 ∈ keys) :
    weightedEval weight p = sumOver keys (fun i => Int.cast (coefficient p i) * weight i) := by
  induction p with
  | nil =>
    change 0 = sumOver keys (fun i => Int.cast (coefficient [] i) * weight i)
    simp only [coefficient, List.map_nil, List.sum_nil, Ring.intCast_zero, Semiring.zero_mul, sumOver_zero]
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    have mem : e ∈ keys := cover (e,c) (by simp)
    change Int.cast c * weight e + weightedEval weight p = _
    rw [ih (fun term member => cover term (by simp [member]))]
    simp only [coefficient, List.map_cons, List.sum_cons, Ring.intCast_add, Semiring.right_distrib]
    rw [sumOver_add]
    change Int.cast c * weight e + _ =
      sumOver keys (fun i => Int.cast (if i = e then c else 0) * weight i) + _
    have term (i : Int) :
        Int.cast (if i = e then c else 0) * weight i = if i = e then Int.cast c * weight i else 0 := by
      split <;> simp [Ring.intCast_zero, Semiring.zero_mul]
    simp only [term, sumOver_single _ _ _ distinct, mem, ↓reduceIte]

theorem weightedEval_congr [CommRing K] (weight : Int → K) {p q : Polynomial}
    (same : ∀ i, coefficient p i = coefficient q i) : weightedEval weight p = weightedEval weight q := by
  let keys := ((p++q).map Prod.fst).eraseDups
  have covers (term : Int × Int) (member : term ∈ p++q) : term.1 ∈ keys := by
    exact List.mem_eraseDups.mpr (List.mem_map_of_mem member)
  rw [weightedEval_on_keys weight p keys (nodup_eraseDups _) (fun term member => covers term (by simp [member])),
    weightedEval_on_keys weight q keys (nodup_eraseDups _) (fun term member => covers term (by simp [member]))]
  simp only [same]

private theorem weightedEval_addTerm [CommRing K] (weight : Int → K) (p : Polynomial) (e c : Int) :
    weightedEval weight (addTerm e c p) = weightedEval weight p + Int.cast c * weight e := by
  calc
    _ = weightedEval weight ((e,c)::p) := by
      apply weightedEval_congr
      intro i
      rw [coefficient_addTerm]
      exact Int.add_comm ..
    _ = _ := Semiring.add_comm ..

theorem weightedEval_addShift [CommRing K] (weight : Int → K)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (p q : Polynomial) (d c : Int) :
    weightedEval weight (addShift p q d c) =
      weightedEval weight p + Int.cast c * weight d * weightedEval weight q := by
  induction q generalizing p with
  | nil => simp only [addShift, List.foldl_nil, weightedEval, sumOver, List.foldr_nil]; grind
  | cons term q ih =>
    obtain ⟨e, a⟩ := term
    change weightedEval weight (addShift (addTerm (e+d) (c*a) p) q d c) =
      weightedEval weight p + Int.cast c*weight d*(Int.cast a*weight e + weightedEval weight q)
    rw [ih, weightedEval_addTerm, Ring.intCast_mul, weightAdd]
    grind

@[simp] theorem weightedEval_nil {K : Type} [CommRing K] (weight : Int → K) :
    weightedEval weight [] = 0 := rfl

@[simp] theorem weightedEval_cons {K : Type} [CommRing K] (weight : Int → K) (e c : Int)
    (p : Polynomial) :
    weightedEval weight ((e,c)::p) = Int.cast c * weight e + weightedEval weight p := rfl

/-- The weighted evaluation recovers the rational specialization. -/
theorem weightedEval_eq_evaluate (t : Rat) (p : Polynomial) :
    weightedEval (fun e => t^e) p = evaluate t p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    change (c : Rat)*t^e + weightedEval (fun e => t^e) p = (c : Rat)*t^e + evaluate t p
    rw [ih]

end Jones.SparseLaurent
