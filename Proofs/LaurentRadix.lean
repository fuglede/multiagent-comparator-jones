import Proofs.SparseLaurentEvaluation
import Init.Data.List.Nat.Range

/-! Signed digits with magnitude less than the radix are uniquely zero
when their integer value is zero. This also applies to Laurent polynomials
after shifting the starting exponent. -/

namespace Jones.SparseLaurent

private def dense (lo : Int) : List Int → Polynomial
  | [] => []
  | d::ds => (lo,d) :: dense (lo+1) ds

private theorem dense_coefficient (lo e : Int) (ds : List Int) :
    coefficient (dense lo ds) e = if e < lo then 0 else ds[(e-lo).toNat]?.getD 0 := by
  induction ds generalizing lo with
  | nil => simp [dense,coefficient]
  | cons d ds ih =>
    change (if e = lo then d else 0) + coefficient (dense (lo+1) ds) e = _
    rw [ih]
    by_cases below : e < lo
    · have alsoBelow : e < lo+1 := by omega
      have ne : e ≠ lo := by omega
      simp [below,alsoBelow,ne]
    · by_cases atBase : e = lo
      · subst e
        simp [show lo < lo+1 by omega]
      · have beyond : ¬e < lo+1 := by omega
        have index : (e-lo).toNat = (e-(lo+1)).toNat+1 := by omega
        simp [below,atBase,beyond,index]

private def digitsValue (base : Int) : List Int → Int
  | [] => 0
  | d::ds => d + base * digitsValue base ds

private theorem evaluate_dense (base lo : Int) (ha : (base : Rat) ≠ 0) (ds : List Int) :
    evaluate (base : Rat) (dense lo ds) = (base : Rat)^lo * (digitsValue base ds : Rat) := by
  induction ds generalizing lo with
  | nil => simp [dense,digitsValue,evaluate,Rat.mul_zero]
  | cons d ds ih =>
    change (d : Rat) * (base : Rat)^lo + evaluate (base : Rat) (dense (lo+1) ds) = _
    rw [ih,Rat.zpow_add ha]
    simp only [digitsValue,Rat.intCast_add,Rat.intCast_mul,Rat.zpow_one]
    grind

private theorem zero_digits (base : Int) (nonzero : base ≠ 0) (ds : List Int)
    (bounded : ∀ d ∈ ds, d.natAbs < base.natAbs) (zero : digitsValue base ds = 0) :
    ∀ d ∈ ds, d = 0 := by
  induction ds with
  | nil => simp
  | cons d tail ih =>
    have equation : d + base * digitsValue base tail = 0 := zero
    have div : base ∣ d := ⟨-digitsValue base tail,by rw [Int.mul_neg]; omega⟩
    have zeroHead := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (bounded d List.mem_cons_self)
    have prod : base * digitsValue base tail = 0 := by simpa [zeroHead] using equation
    have zeroTail := (Int.mul_eq_zero.mp prod).resolve_left nonzero
    intro x hx
    rcases List.mem_cons.mp hx with rfl | inTail
    · exact zeroHead
    · exact ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy)) zeroTail x inTail

/-- An exact value of zero at a radix larger than every coefficient
magnitude certifies that a finitely supported Laurent polynomial is zero. -/
theorem coefficients_zero_of_large_radix (p : Polynomial) (base lo : Int) (width : Nat)
    (nonzero : base ≠ 0) (bounded : ∀ e, (coefficient p e).natAbs < base.natAbs)
    (outside : ∀ e, e < lo ∨ lo+(width : Int) ≤ e → coefficient p e = 0)
    (zero : evaluate (base : Rat) p = 0) : ∀ e, coefficient p e = 0 := by
  let ds := (List.range width).map fun i : Nat => coefficient p (lo+(i : Int))
  have dense_eq (e : Int) : coefficient (dense lo ds) e = coefficient p e := by
    rw [dense_coefficient]
    by_cases below : e < lo
    · simp [below,outside e (.inl below)]
    · by_cases above : lo+(width : Int) ≤ e
      · have beyond : ds.length ≤ (e-lo).toNat := by simp [ds]; omega
        simp [below,List.getElem?_eq_none beyond,outside e (.inr above)]
      · have within : (e-lo).toNat < width := by omega
        have recovered : lo+((e-lo).toNat : Int) = e := by omega
        simp only [below,ite_false,ds,List.getElem?_map,List.getElem?_range within,
          Option.map_some,Option.getD_some,recovered]
  have hbase : (base : Rat) ≠ 0 := by
    intro h
    apply nonzero
    exact Rat.intCast_inj.mp (h.trans Rat.intCast_zero.symm)
  have eval := (evaluate_congr (base : Rat) dense_eq).trans zero
  rw [evaluate_dense base lo hbase ds] at eval
  have notPowZero : (base : Rat)^lo ≠ 0 := by
    intro eq
    have inverse := Rat.zpow_add hbase lo (-lo)
    rw [show lo + -lo = 0 by omega,Rat.zpow_zero,eq,Rat.zero_mul] at inverse
    exact (by decide : (1 : Rat) ≠ 0) inverse
  have zn := (Rat.mul_eq_zero.mp eval).resolve_left notPowZero
  have z : digitsValue base ds = 0 := Rat.intCast_inj.mp (zn.trans Rat.intCast_zero.symm)
  have all := zero_digits base nonzero ds (by
    intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    exact bounded _) z
  intro e
  by_cases out : e < lo ∨ lo+(width : Int) ≤ e
  · exact outside e out
  · have within : (e-lo).toNat < width := by omega
    have recovered : lo+((e-lo).toNat : Int) = e := by omega
    exact all _ (List.mem_map.mpr ⟨(e-lo).toNat,List.mem_range.mpr within,by rw [recovered]⟩)

end Jones.SparseLaurent
