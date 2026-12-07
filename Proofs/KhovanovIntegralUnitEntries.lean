import Proofs.KhovanovIntegralCanonicalClass

/-! Each signed reduced Bar–Natan matrix entry at H = 1 is zero,
one, or minus one. The canonical vector has the same coefficient
bound. -/

namespace Jones.Khovanov.IntegralIdempotents

open ConcreteCube (State states mem_states raise raise_same raise_other)
open BasepointSaddle (mul_sum_map)
open UnreducedCube (sum_delta_int sum_const_zero int_sum_perm)

variable {n : Nat} {word : BraidWord n}

private theorem localRule_unit (sp xa xb ya yb : Bool) : (localRule sp xa xb ya yb).natAbs ≤ 1 := by
  cases sp <;> cases xa <;> cases xb <;> cases ya <;> cases yb <;> decide

private theorem signedEdge_unit (i : Fin word.length) (s t : State word) : (signedEdge i s t).natAbs ≤ 1 := by
  by_cases on : s.bits i = false ∧ t.bits = raise s.bits i
  · rw [signedEdge_on i s t on.1 on.2,Int.natAbs_mul]
    have sign : (if preservesPassive i s t then CubeSigns.edgeSign s.bits i else 0 : Int).natAbs ≤ 1 := by
      split
      · unfold CubeSigns.edgeSign
        split <;> decide
      · decide
    exact Nat.le_trans (Nat.mul_le_mul_right _ sign) (by simpa only [Nat.one_mul] using localRule_unit ..)
  · rw [signedEdge_off i s t on]
    decide

theorem raise_enabled_unique {s t : State word} {i j : Fin word.length}
    (hi : s.bits i = false ∧ t.bits = raise s.bits i)
    (hj : s.bits j = false ∧ t.bits = raise s.bits j) : i = j := by
  apply Classical.byContradiction
  intro ne
  have yes : t.bits i = true := (congrFun hi.2 i).trans (raise_same s.bits i)
  have no : t.bits i = false := (congrFun hj.2 i).trans ((raise_other s.bits ne).trans hi.1)
  exact Bool.noConfusion (yes.symm.trans no)

private theorem edge_sum_eq {s t : State word} (i : Fin word.length)
    (on : s.bits i = false ∧ t.bits = raise s.bits i) :
    ((List.finRange word.length).map fun j => signedEdge j s t).sum = signedEdge i s t := by
  let indices := List.finRange word.length
  rw [int_sum_perm _ (List.perm_cons_erase (List.mem_finRange i))]
  have zeroRest : ((indices.erase i).map fun j => signedEdge j s t).sum = 0 := by
    rw [← sum_const_zero (indices.erase i)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact signedEdge_off j s t (fun h => (List.nodup_finRange _).not_mem_erase
      (raise_enabled_unique h on ▸ hj))
  change signedEdge i s t + ((indices.erase i).map fun j => signedEdge j s t).sum = _
  rw [zeroRest,Int.add_zero]

private theorem edge_sum_zero {s t : State word}
    (off : ¬ ∃ i, s.bits i = false ∧ t.bits = raise s.bits i) :
    ((List.finRange word.length).map fun i => signedEdge i s t).sum = 0 := by
  rw [← sum_const_zero (List.finRange word.length)]
  exact congrArg List.sum (List.map_congr_left (fun i _ => signedEdge_off i s t (fun h => off ⟨i,h⟩)))

private theorem integralSpecialization_basis_eq (s t : State word) :
    RationalBarNatan.integralSpecialization (fun u => if s == u then 1 else 0) t =
      ((List.finRange word.length).map fun i => signedEdge i s t).sum := by
  let f (u : State word) := ((List.finRange word.length).map fun i => signedEdge i u t).sum
  rw [integralSpecialization_apply]
  simp only [← mul_sum_map]
  have entry (u : State word) : (if s == u then (1 : Int) else 0) * f u =
      if u == s then f u else 0 := by
    by_cases same : s = u
    · simp [same]
    · simp [same,Ne.symm same]
  change ((states word).map (fun u => (if s == u then (1 : Int) else 0) * f u)).sum = f s
  simp only [entry,sum_delta_int (states word) (ConcreteCube.states_nodup word) s (mem_states s)]

private def saddleEntryValue (i : Fin word.length) (s t : State word) : Int :=
  if !s.bits i && (List.finRange word.length).all (fun j => t.bits j == raise s.bits i j) &&
      preservesPassive i s t then
    let a := BraidCubeDifferential.leftSource word i
    let b := BraidCubeDifferential.rightSource word i
    CubeSigns.edgeSign s.bits i * localRule (BarNatanConcreteSaddles.splitAt i s)
      (s.color a) (s.color b) (t.color a) (t.color b)
  else 0

private theorem saddleEntryValue_eq (i : Fin word.length) (s t : State word) :
    saddleEntryValue i s t = signedEdge i s t := by
  classical
  have bits : (List.finRange word.length).all (fun j => t.bits j == raise s.bits i j) = true ↔
      t.bits = raise s.bits i := by
    simp [List.all_eq_true,funext_iff]
  unfold saddleEntryValue signedEdge
  apply ite_cond_congr
  apply propext
  rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff,bits,and_assoc]
  cases s.bits i <;> simp

/-- Evaluate one integral matrix entry directly from the signed
saddles between its source and target. -/
def integralSpecializationBasisEntry (s t : State word) : Int :=
  ((List.finRange word.length).map fun i => saddleEntryValue i s t).sum

theorem integralSpecializationBasisEntry_eq (s t : State word) :
    integralSpecializationBasisEntry s t =
      RationalBarNatan.integralSpecialization (fun u => if s == u then 1 else 0) t := by
  rw [integralSpecialization_basis_eq,integralSpecializationBasisEntry]
  simp only [saddleEntryValue_eq]

/-- Every nonzero entry comes from a single enabled saddle. -/
theorem integralSpecialization_basis_of_nonzero (s t : State word)
    (nonzero : RationalBarNatan.integralSpecialization (fun u => if s == u then 1 else 0) t ≠ 0) :
    ∃ i, s.bits i = false ∧ t.bits = raise s.bits i ∧
      RationalBarNatan.integralSpecialization (fun u => if s == u then 1 else 0) t = signedEdge i s t := by
  rw [integralSpecialization_basis_eq] at nonzero ⊢
  have active : ∃ i, s.bits i = false ∧ t.bits = raise s.bits i :=
    Classical.byContradiction fun off => nonzero (edge_sum_zero off)
  obtain ⟨i,on⟩ := active
  exact ⟨i,on.1,on.2,edge_sum_eq i on⟩

/-- The selected source basis vector contributes an entry of modulus
at most one to each target state. -/
theorem integralSpecialization_basis_unit (s t : State word) :
    (RationalBarNatan.integralSpecialization (fun u => if s == u then 1 else 0) t).natAbs ≤ 1 := by
  by_cases nonzero : RationalBarNatan.integralSpecialization (fun u => if s == u then 1 else 0) t ≠ 0
  · obtain ⟨i,_,_,eq⟩ := integralSpecialization_basis_of_nonzero s t nonzero
    rw [eq]
    exact signedEdge_unit i s t
  · have zero := Classical.byContradiction (fun h => nonzero h)
    rw [zero]
    decide

private theorem tensor_toMonomial_unit (cs : ComponentGraph.Components) (a b : Vertex → Bool) :
    (tensor toMonomial cs a b).natAbs ≤ 1 := by
  induction cs with
  | nil => exact Nat.le_refl 1
  | cons c cs ih =>
    change (toMonomial (a (c.headD ChainBasis.mark)) (b (c.headD ChainBasis.mark)) * tensor toMonomial cs a b).natAbs ≤ 1
    rw [Int.natAbs_mul]
    have bound (x y : Bool) : (toMonomial x y).natAbs ≤ 1 := by cases x <;> cases y <;> decide
    simpa only [Nat.one_mul] using Nat.mul_le_mul (bound _ _) ih

/-- Every coefficient of the canonical reduced idempotent is a unit
or zero in the monomial basis. -/
theorem canonicalVector_unit (word : BraidWord n) (t : State word) : (canonicalVector word t).natAbs ≤ 1 := by
  by_cases on : t.bits = (BarNatanColoring.canonical word).bits
  · rw [canonicalVector,ite_eq_left on]
    exact tensor_toMonomial_unit ..
  · rw [canonicalVector_off on]
    decide

end Jones.Khovanov.IntegralIdempotents
