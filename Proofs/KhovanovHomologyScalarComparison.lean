import Proofs.KhovanovTwoPrimarySaturation
import Proofs.KhovanovBraidFilteredComparison

/-! Lift independent binary homology representatives to rational
homology through an integral complex with boundaries saturated at two. -/

namespace Jones.Khovanov.IntegralRank

open UnreducedCube (parity eq_twice_of_parity_false)

variable {α : Type} {r : Nat}

/-- Binary cocycles whose classes are independent modulo boundaries. -/
def IndependentBinaryCycles (d : Pivot.Complex α) (cycles : Fin r → Pivot.Vector α) : Prop :=
  (∀ i, d.d (cycles i) = Pivot.zero) ∧
    ∀ c v, d.d v = binaryCombination cycles c → c = Pivot.zero

/-- Lifts of independent binary classes stay independent over the
integers when the integral boundary lattice is saturated at two. -/
theorem SaturatedAtTwo.independentCycles_of_modTwo {d : (α → Int) → α → Int}
    (saturated : SaturatedAtTwo d) (binary : Pivot.Complex α)
    (compatible : ∀ z, (fun t => parity (d z t)) = binary.d (fun t => parity (z t)))
    (cycles : Fin r → α → Int) (closed : ∀ i, d (cycles i) = fun _ => 0)
    (classes : IndependentBinaryCycles binary (fun i t => parity (cycles i t))) :
    IndependentCycleRepresentatives d cycles := by
  refine ⟨closed, ?_⟩
  intro coeff w boundary
  funext j
  have descend (size : Nat) : ∀ (c : Fin r → Int), (c j).natAbs ≤ size →
      (∃ v, d v = integralCombination cycles c) → c j = 0 := by
    induction size using Nat.strongRecOn with
    | ind size ih =>
      rintro c bound ⟨v, relation⟩
      by_cases zero : c j = 0
      · exact zero
      · have even := classes.2 (fun i => parity (c i)) (fun t => parity (v t)) (by
          rw [← compatible, relation, parity_integralCombination])
        let half (i : Fin r) := c i / 2
        have twice : c = fun i => 2 * half i :=
          funext (fun i => eq_twice_of_parity_false (congrFun even i))
        have doubled : d v = fun t => 2 * integralCombination cycles half t := by
          rw [relation, twice, integralCombination_double]
        have atJ : c j = 2 * half j := congrFun twice j
        have positive : 0 < (half j).natAbs := Int.natAbs_pos.mpr (by omega)
        have magnitudes := congrArg Int.natAbs atJ
        rw [Int.natAbs_mul] at magnitudes
        change (c j).natAbs = 2 * (half j).natAbs at magnitudes
        have smaller : (half j).natAbs < size := by omega
        have halfZero := ih (half j).natAbs smaller half (Nat.le_refl _)
          (saturated (integralCombination cycles half) v doubled)
        omega
  exact descend (coeff j).natAbs coeff (Nat.le_refl _) ⟨w, boundary⟩

open RationalFiltration (Linear)

theorem rationalCombination_scale_coeff (a : Rat) (family : Fin r → α → Rat) (c : Fin r → Rat) :
    rationalCombination family (fun i => a * c i) = RationalFiltration.scale a (rationalCombination family c) := by
  have onList (l : List (Fin r)) (t : α) :
      (l.map (fun i => (a * c i) * family i t)).sum = a * (l.map (fun i => c i * family i t)).sum := by
    induction l with
    | nil => exact (Rat.mul_zero a).symm
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Rat.mul_add, Rat.mul_assoc]
  exact funext (onList (List.finRange r))

/-- Integral homology independence survives extension to the rationals.
Clear denominators in the coefficients and the boundary preimage together. -/
theorem IndependentCycleRepresentatives.rationalize [DecidableEq α]
    (basis : List α) (complete : ∀ t, t ∈ basis)
    {d : (α → Int) → α → Int} (rational : Linear α)
    (compatible : ∀ z, (fun t => (d z t : Rat)) = rational (fun t => (z t : Rat)))
    {cycles : Fin r → α → Int} (classes : IndependentCycleRepresentatives d cycles) :
    IndependentRationalCycles rational.map (fun i t => (cycles i t : Rat)) := by
  refine ⟨fun i => (compatible _).symm.trans ?_, ?_⟩
  · rw [classes.1 i]
    rfl
  · intro c v relation
    let combined := basis.map (Sum.inl : α → α ⊕ Fin r) ++ (List.finRange r).map Sum.inr
    have all (t : α ⊕ Fin r) : t ∈ combined := by
      cases t with
      | inl t => exact List.mem_append_left _ (List.mem_map_of_mem (complete t))
      | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))
    obtain ⟨a, nonzero, lifts, liftEq⟩ := clear_denominators combined all (Sum.elim v c)
    let coeff (i : Fin r) := lifts (Sum.inr i)
    let preimage (t : α) := lifts (Sum.inl t)
    let rationalCycles (i : Fin r) (t : α) : Rat := cycles i t
    have liftC (i : Fin r) : (coeff i : Rat) = a * c i := congrFun liftEq (Sum.inr i)
    have liftV : (fun t => (preimage t : Rat)) = RationalFiltration.scale a v :=
      funext (fun t => congrFun liftEq (Sum.inl t))
    have scaledCombination :
        (fun t => (integralCombination cycles coeff t : Rat)) =
          RationalFiltration.scale a (rationalCombination rationalCycles c) := by
      rw [← rationalCombination_scale_coeff]
      funext t
      unfold integralCombination rationalCombination
      rw [sum_intCast]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      change ((coeff i * cycles i t : Int) : Rat) = (a * c i) * (cycles i t : Rat)
      rw [Rat.intCast_mul, liftC]
    have boundary : d preimage = integralCombination cycles coeff := by
      have cast : (fun t => (d preimage t : Rat)) = fun t => (integralCombination cycles coeff t : Rat) := by
        rw [compatible, liftV, rational.map_scale, scaledCombination]
        change RationalFiltration.scale a (rational.map v) = _
        rw [relation]
      exact funext (fun t => Rat.intCast_inj.mp (congrFun cast t))
    have zero := classes.2 coeff preimage boundary
    funext i
    have atI := liftC i
    rw [show coeff i = 0 from congrFun zero i] at atI
    exact (Rat.mul_eq_zero.mp atI.symm).resolve_left nonzero

/-- Any independent binary family gives an independent rational family
when the boundaries are saturated at two. -/
theorem independentRationalCycles_of_binary [DecidableEq α]
    (basis : List α) (complete : ∀ t, t ∈ basis)
    {d : (α → Int) → α → Int} (saturated : SaturatedAtTwo d)
    (mapAdd : ∀ u v, d (fun t => u t + v t) = fun t => d u t + d v t)
    (mapScale : ∀ (a : Int) v, d (fun t => a * v t) = fun t => a * d v t)
    (binary : Pivot.Complex α) (binaryCompatible : ∀ z, (fun t => parity (d z t)) = binary.d (fun t => parity (z t)))
    (rational : Linear α) (rationalCompatible : ∀ z, (fun t => (d z t : Rat)) = rational (fun t => (z t : Rat)))
    (cycles : Fin r → Pivot.Vector α) (classes : IndependentBinaryCycles binary cycles) :
    ∃ z : Fin r → α → Int, (∀ i, (fun t => parity (z i t)) = cycles i) ∧
      IndependentCycleRepresentatives d z ∧ IndependentRationalCycles rational.map (fun i t => (z i t : Rat)) := by
  classical
  have lift (i : Fin r) := saturated.lift_cycle mapAdd mapScale binary binaryCompatible (cycles i) (classes.1 i)
  let z (i : Fin r) := (lift i).choose
  have reduction (i : Fin r) : (fun t => parity (z i t)) = cycles i := (lift i).choose_spec.2
  have closed (i : Fin r) : d (z i) = fun _ => 0 := (lift i).choose_spec.1
  have independence := saturated.independentCycles_of_modTwo binary binaryCompatible z closed (by
    rwa [show (fun i t => parity (z i t)) = cycles from funext reduction])
  exact ⟨z, reduction, independence, independence.rationalize basis complete rational rationalCompatible⟩

open RationalFiltration (zero add scale sub)

private theorem rationalCombination_cons (v : α → Rat) (cycles : Fin r → α → Rat)
    (c : Fin (r+1) → Rat) :
    rationalCombination (Fin.cases v cycles) c =
      add (scale (c 0) v) (rationalCombination cycles (fun i => c i.succ)) := by
  funext t
  simp [rationalCombination, List.finRange_succ, List.map_map, Function.comp_def, add, scale]

/-- An independent family that reaches the rank bound spans rational
homology. Otherwise one more cycle would extend the family. -/
theorem IndependentRationalCycles.spans_of_rank_bound {d : Linear α}
    {cycles : Fin r → α → Rat} (classes : IndependentRationalCycles d.map cycles)
    (capacity : ∀ v : Fin (r+1) → α → Rat, IndependentRationalCycles d.map v → False)
    (v : α → Rat) (closed : d v = zero) :
    ∃ c w, d w = sub v (rationalCombination cycles c) := by
  apply Classical.byContradiction
  intro noSpan
  apply capacity (Fin.cases v cycles)
  refine ⟨fun i => Fin.cases closed classes.1 i, ?_⟩
  intro c w relation
  rw [rationalCombination_cons] at relation
  have headZero : c 0 = 0 := by
    apply Classical.byContradiction
    intro nonzero
    let a := (c 0)⁻¹
    let tail (i : Fin r) := c i.succ
    apply noSpan
    refine ⟨fun i => (-a) * tail i, scale a w, ?_⟩
    rw [d.map_scale, rationalCombination_scale_coeff]
    have atAll : d w = add (scale (c 0) v) (rationalCombination cycles tail) := relation
    rw [atAll]
    funext t
    change a * (c 0 * v t + rationalCombination cycles tail t) =
      v t - (-a) * rationalCombination cycles tail t
    have unit : a * c 0 = 1 := Rat.inv_mul_cancel (c 0) nonzero
    rw [Rat.mul_add, ← Rat.mul_assoc a, unit, Rat.one_mul, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg]
  have tailRelation : d.map w = rationalCombination cycles (fun i => c i.succ) := by
    rw [relation, headZero]
    exact funext (fun t => by simp [add, scale, Rat.zero_mul, Rat.zero_add])
  have tailZero := classes.2 (fun i => c i.succ) w tailRelation
  exact funext (fun i => Fin.cases headZero (fun j => congrFun tailZero j) i)

end Jones.Khovanov.IntegralRank
