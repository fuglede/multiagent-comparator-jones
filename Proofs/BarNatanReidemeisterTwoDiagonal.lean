import Proofs.BarNatanReidemeisterTwoLinear

/-! Prefix and suffix differential identities for Reidemeister II. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open ConcreteCube Linearization Pivot
open BarNatan (differential downFlag setState setState_bits_at setState_bits_other)
open Classical

noncomputable section

variable {n : Nat}

private theorem prefix_sum {m : Nat} (sign : Sign) (f : Fin (m+2) → Bool) :
    sum (List.finRange (m+2)) f =
      (f (positiveIndex sign) ^^ (f (negativeIndex sign) ^^ sum (List.finRange m) (fun j => f j.succ.succ))) := by
  have one : (0 : Fin (m+1)).succ = (1 : Fin (m+2)) := rfl
  rw [List.finRange_succ, sum_cons, sum_map_eq, List.finRange_succ, sum_cons, sum_map_eq, one]
  cases sign <;> simp [positiveIndex, negativeIndex, Bool.xor_left_comm]

variable (i : Fin n) (sign : Sign) (w : BraidWord n)

private abbrev Node := PairState i sign w
private abbrev Cochain := Pivot.Vector (Node i sign w)

private def term (v : Cochain i sign w) (t : Node i sign w) (j : Fin (pairWord i sign w).length) : Bool :=
  downFlag t j && v (setState t j false)

private def tailD (v : Cochain i sign w) (t : Node i sign w) : Bool :=
  sum (List.finRange w.length) (fun j => term i sign w v t j.succ.succ)

private theorem differential_split (v : Cochain i sign w) (t : Node i sign w) : differential v t =
    (term i sign w v t (positiveIndex sign) ^^ (term i sign w v t (negativeIndex sign) ^^ tailD i sign w v t)) :=
  prefix_sum sign (term i sign w v t)

private theorem positive_lower (t : Node i sign w) (h : downFlag t (positiveIndex sign) = true) :
    t.bits (positiveIndex sign) = true ∧
      (setState t (positiveIndex sign) false).bits (positiveIndex sign) = false ∧
      (setState t (positiveIndex sign) false).bits (negativeIndex sign) = t.bits (negativeIndex sign) := by
  obtain ⟨on,free⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨on,setState_bits_at _ _ _ free,setState_bits_other _ _ (Ne.symm (positive_ne_negative sign))⟩

private theorem negative_lower (t : Node i sign w) (h : downFlag t (negativeIndex sign) = true) :
    t.bits (negativeIndex sign) = true ∧
      (setState t (negativeIndex sign) false).bits (negativeIndex sign) = false ∧
      (setState t (negativeIndex sign) false).bits (positiveIndex sign) = t.bits (positiveIndex sign) := by
  obtain ⟨on,free⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨on,setState_bits_at _ _ _ free,setState_bits_other _ _ (positive_ne_negative sign)⟩

private theorem through_iff_tail (t : Node i sign w) (j : Fin w.length) :
    Through i sign w (setState t j.succ.succ false) ↔ Through i sign w t := by
  rw [Through, Through, vertical_iff_bits sign, vertical_iff_bits sign,
    setState_bits_other _ _ (Ne.symm (tail_ne_positive sign j)),setState_bits_other _ _ (Ne.symm (tail_ne_negative sign j))]

private theorem cap_iff_tail (t : Node i sign w) (j : Fin w.length) :
    DoubleCap i sign w (setState t j.succ.succ false) ↔ DoubleCap i sign w t := by
  rw [DoubleCap, DoubleCap, cap_iff_bits sign, cap_iff_bits sign,
    setState_bits_other _ _ (Ne.symm (tail_ne_positive sign j)),setState_bits_other _ _ (Ne.symm (tail_ne_negative sign j))]

private theorem through_head_negative (v : Vector (State w)) (t : Node i sign w) :
    term i sign w (includeThrough i sign w v) t (negativeIndex sign) = false := by
  cases h : downFlag t (negativeIndex sign) with
  | false => simp [term, h]
  | true =>
    have off := (negative_lower i sign w t h).2.1
    have no : ¬ Through i sign w (setState t (negativeIndex sign) false) := by
      intro yes
      have on := ((vertical_iff_bits sign _).mp yes).2
      rw [off] at on
      contradiction
    simp [term, h, includeThrough, no]

private theorem through_head_positive (v : Vector (State w)) (t : Node i sign w) (notTop : ¬Upper i sign w t) :
    term i sign w (includeThrough i sign w v) t (positiveIndex sign) = false := by
  cases h : downFlag t (positiveIndex sign) with
  | false => simp [term, h]
  | true =>
    obtain ⟨on,_,same⟩ := positive_lower i sign w t h
    have no : ¬ Through i sign w (setState t (positiveIndex sign) false) := by
      intro yes
      have neg := ((vertical_iff_bits sign _).mp yes).2
      exact notTop ((upper_iff_bits sign _).mpr ⟨on, same.symm.trans neg⟩)
    simp [term, h, includeThrough, no]

private theorem through_tail (v : Vector (State w)) (t : Node i sign w) :
    tailD i sign w (includeThrough i sign w v) t = includeThrough i sign w (differential v) t := by
  by_cases h : Through i sign w t
  · rw [tailD, includeThrough, dite_eq_left h, differential]
    apply sum_congr
    intro j _
    have prev := set_tail_through i sign w h j false
    have flag : downFlag t j.succ.succ = downFlag (forgetThrough i sign w t h) j := by
      simp only [downFlag, forgetThrough_bits, forgetThrough_free, tailBits]
    rw [term, flag, includeThrough, dite_eq_left prev, forgetThrough_set_tail i sign w t h j false]
  · rw [tailD, includeThrough, dite_eq_right h, ← sum_false (List.finRange w.length)]
    apply sum_congr
    intro j _
    have no : ¬ Through i sign w (setState t j.succ.succ false) := fun y => h ((through_iff_tail i sign w t j).mp y)
    simp [term, includeThrough, no]

/-- The through differential is the old differential plus an upper-sector correction. -/
theorem includeThrough_differential (v : Vector (State w)) :
    differential (includeThrough i sign w v) =
      add (includeThrough i sign w (differential v)) (keepUpper i sign w (differential (includeThrough i sign w v))) := by
  funext t
  by_cases top : Upper i sign w t
  · have no : ¬ Through i sign w t := by
      intro through
      have yes := ((upper_iff_bits sign t.bits).mp top).1
      rw [((vertical_iff_bits sign t.bits).mp through).1] at yes
      contradiction
    simp [add, keepUpper, top, includeThrough, no]
  · change differential (includeThrough i sign w v) t =
      (includeThrough i sign w (differential v) t ^^ keepUpper i sign w (differential (includeThrough i sign w v)) t)
    rw [keepUpper, ite_eq_right top, differential_split, through_head_positive i sign w _ _ top,
      through_head_negative, through_tail]
    simp

/-- On a cycle, the differential of vertical insertion is supported entirely in the upper sector. -/
theorem through_residual (v : Vector (State w)) (cycle : differential v = zero) :
    keepUpper i sign w (differential (includeThrough i sign w v)) = differential (includeThrough i sign w v) := by
  have empty : includeThrough i sign w zero = zero := by
    funext t
    by_cases through : Through i sign w t <;> simp [includeThrough, through, zero]
  simpa only [cycle, empty, zero_add] using (includeThrough_differential i sign w v).symm

private theorem dup_head_positive (v : Cochain i sign w) (t : Node i sign w) :
    term i sign w (duplicateCircle i sign w v) t (positiveIndex sign) = false := by
  cases h : downFlag t (positiveIndex sign) with
  | false => simp [term, h]
  | true =>
    have off := (positive_lower i sign w t h).2.1
    have no : ¬ DoubleCap i sign w (setState t (positiveIndex sign) false) := by
      intro yes
      have on := ((cap_iff_bits sign _).mp yes).1
      rw [off] at on
      contradiction
    simp [term, h, duplicateCircle, no]

private theorem dup_head_negative (v : Cochain i sign w) (t : Node i sign w) :
    term i sign w (duplicateCircle i sign w v) t (negativeIndex sign) = keepUpper i sign w v t := by
  by_cases top : Upper i sign w t
  · have flag : downFlag t (negativeIndex sign) = true :=
      Bool.and_eq_true_iff.mpr ⟨((upper_iff_bits sign _).mp top).2, upper_free_negative i sign w t top⟩
    rw [term, flag, duplicateCircle, dite_eq_left (upper_predecessor_cap i sign w t top),
      upper_predecessor_recover i sign w t top]
    simp [keepUpper, top]
  · rw [keepUpper, ite_eq_right top]
    cases h : downFlag t (negativeIndex sign) with
    | false => simp [term, h]
    | true =>
      obtain ⟨on,_,same⟩ := negative_lower i sign w t h
      have no : ¬ DoubleCap i sign w (setState t (negativeIndex sign) false) := by
        intro yes
        have pos := ((cap_iff_bits sign _).mp yes).1
        exact top ((upper_iff_bits sign _).mpr ⟨same.symm.trans pos,on⟩)
      simp [term, h, duplicateCircle, no]

private theorem upper_tail_only (v : Cochain i sign w) (support : keepUpper i sign w v = v)
    (t : Node i sign w) : differential v t = tailD i sign w v t := by
  have off (s : Node i sign w) (h : ¬Upper i sign w s) : v s = false := by
    simpa [keepUpper, h] using (congrFun support s).symm
  have pos : term i sign w v t (positiveIndex sign) = false := by
    cases h : downFlag t (positiveIndex sign) with
    | false => simp [term, h]
    | true =>
      have low := (positive_lower i sign w t h).2.1
      have no : ¬Upper i sign w (setState t (positiveIndex sign) false) := by
        intro yes
        have bad := ((upper_iff_bits sign _).mp yes).1
        rw [low] at bad
        contradiction
      simp [term, h, off _ no]
  have neg : term i sign w v t (negativeIndex sign) = false := by
    cases h : downFlag t (negativeIndex sign) with
    | false => simp [term, h]
    | true =>
      have low := (negative_lower i sign w t h).2.1
      have no : ¬Upper i sign w (setState t (negativeIndex sign) false) := by
        intro yes
        have bad := ((upper_iff_bits sign _).mp yes).2
        rw [low] at bad
        contradiction
      simp [term, h, off _ no]
  rw [differential_split, pos, neg, Bool.false_xor, Bool.false_xor]

private theorem dup_tail (v : Cochain i sign w) (support : keepUpper i sign w v = v) (t : Node i sign w) :
    tailD i sign w (duplicateCircle i sign w v) t = duplicateCircle i sign w (differential v) t := by
  by_cases h : DoubleCap i sign w t
  · rw [tailD, duplicateCircle, dite_eq_left h, upper_tail_only i sign w v support, tailD]
    apply sum_congr
    intro j _
    have prev := set_tail_cap i sign w h j false
    have same : (removeCircle i sign w t h).bits j.succ.succ = t.bits j.succ.succ := by
      rw [removeCircle_bits, upperBits, withPrefix_tail]
      rfl
    have flag : downFlag (removeCircle i sign w t h) j.succ.succ = downFlag t j.succ.succ := by
      rw [downFlag, downFlag, removeCircle_free, same]
    rw [term, term, flag, duplicateCircle, dite_eq_left prev, removeCircle_set_tail i sign w t h j false]
  · rw [tailD, duplicateCircle, dite_eq_right h, ← sum_false (List.finRange w.length)]
    apply sum_congr
    intro j _
    have no : ¬ DoubleCap i sign w (setState t j.succ.succ false) := fun y => h ((cap_iff_tail i sign w t j).mp y)
    simp [term, duplicateCircle, no]

/-- The extra-circle insertion is a section of the upper differential,
with the suffix term given by the upper differential itself. -/
theorem duplicateCircle_differential (v : Cochain i sign w) (support : keepUpper i sign w v = v) :
    differential (duplicateCircle i sign w v) = add v (duplicateCircle i sign w (differential v)) := by
  funext t
  rw [differential_split, dup_head_positive, dup_head_negative, support, dup_tail i sign w v support, Bool.false_xor]
  rfl

end

end Jones.Khovanov.BarNatanReidemeisterTwo
