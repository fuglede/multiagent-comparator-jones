import Proofs.TwoPowerCongruenceSaturation

/-! Unequal coefficients on two-entry columns can force large congruence
obstructions even when each column is primitive. -/

namespace Jones.Khovanov.TwoPowerCongruence

private def matrix (v : Int) (i s : Fin 3) : Int :=
  if s = 0 then if i = 0 then 1 else if i = 1 then -v else 0
  else if s = 1 then if i = 0 then 0 else if i = 1 then v + 1 else -1
  else if i = 0 then v + 1 else if i = 1 then 0 else -v

private def target (i : Fin 3) : Int := if i = 0 then 1 else 0

private def weight (v : Int) (i : Fin 3) : Int := if i = 0 then v else if i = 1 then 1 else v+1

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have exhaustive : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  exact exhaustive i

private theorem finRange_three : List.finRange 3 = [0,1,2] := rfl

private theorem kills_columns (v : Int) (s : Fin 3) :
    dot (List.finRange 3) (weight v) (fun i => matrix v i s) = 0 := by
  rcases fin3_cases s with rfl | rfl | rfl <;>
    simp [dot,finRange_three,matrix,weight] <;> try omega
  rw [Int.mul_comm v (v+1)]
  rw [Int.mul_neg]
  omega

private theorem pairs_target (v : Int) : dot (List.finRange 3) (weight v) target = v := by
  simp [dot,finRange_three,weight,target]

private theorem threshold_matrix (e : Nat) : threshold 3 3 (matrix (2^e)) target = some e := by
  apply (threshold_eq_some_iff e 3 3 _ _).mpr
  constructor
  · let x (s : Fin 3) : Int := if s = 0 then 1 else 0
    refine ⟨x, fun i _ => ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [target, dot, finRange_three, matrix, x]
  · intro soluble
    have div := soluble_pairing_dvd (e+1) _ _ _ soluble (weight (2^e))
      (fun s => by rw [kills_columns]; exact Int.dvd_zero _)
    rw [pairs_target] at div
    have pos : 0 < (2 : Int)^e := Int.pow_pos (by decide)
    have larger : (2 : Int)^e < (2 : Int)^(e+1) := Int.pow_lt_pow_of_lt (by decide) (by omega)
    exact (Int.not_le.mpr larger) (Int.le_of_dvd pos div)

private theorem support_two (v : Int) (positive : 0 < v) (s : Fin 3) :
    (rowSources (fun i => matrix v i s)).length = 2 := by
  have nv : v ≠ 0 := by omega
  have succNe : v+1 ≠ 0 := by omega
  rcases fin3_cases s with rfl | rfl | rfl <;>
    simp [rowSources,finRange_three,matrix,nv,succNe]

private theorem primitive (v : Int) (s : Fin 3) : (columnContent (matrix v) s).natAbs = 1 := by
  apply Nat.dvd_one.mp
  change _ ∣ (1 : Int).natAbs
  apply Int.natAbs_dvd_natAbs.mpr
  rcases fin3_cases s with rfl | rfl | rfl
  · simpa [matrix] using columnContent_dvd (matrix v) 0 0
  · apply Int.dvd_neg.mp
    simpa [matrix] using columnContent_dvd (matrix v) 2 1
  · have first : columnContent (matrix v) 2 ∣ v+1 := by
      simpa [matrix] using columnContent_dvd (matrix v) 0 2
    have third : columnContent (matrix v) 2 ∣ -v := by
      simpa [matrix] using columnContent_dvd (matrix v) 2 2
    have sum := Int.dvd_add first third
    have one : v + 1 + -v = 1 := by omega
    rwa [one] at sum

/-- Primitive two-entry columns can have arbitrarily large obstruction order
with a single unit target. An incidence weight bound therefore requires
coefficient hypotheses in addition to the support size. -/
theorem exists_primitive_two_entry_system_at_threshold (e : Nat) :
    ∃ system : CongruenceSystem,
      (∀ s, (rowSources (fun i => system.matrix i s)).length = 2 ∧
        (columnContent system.matrix s).natAbs = 1) ∧
      targetL1Norm system.target = 1 ∧ system.threshold = some e ∧ ¬ system.RationallySoluble := by
  let v : Int := 2^e
  let system : CongruenceSystem := ⟨3,3,matrix v,target⟩
  have positive : 0 < v := Int.pow_pos (by decide)
  refine ⟨system,fun s => ⟨support_two v positive s,primitive v s⟩,?_,threshold_matrix e,?_⟩
  · change targetL1Norm target = 1
    decide
  · apply system.not_rationallySoluble_of_annihilator (weight v) (kills_columns v)
    change dot (List.finRange 3) (weight v) target ≠ 0
    rw [pairs_target]
    omega

end Jones.Khovanov.TwoPowerCongruence
