import Proofs.BarNatanReidemeisterTwoThrough

/-! How the vertical and interior-circle charts interact with the diagonal differential. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open ComponentGraph ConcreteCube ResolutionComponents SmoothingBlockReduction
open BarNatanColoring (free coloring_iff_rows free_iff_all_equal)
open BarNatan (setState setState_color setState_bits_at setState_bits_other)
open ReidemeisterTwoSmoothing (block)

noncomputable section

variable {n : Nat}

private theorem at_update {u : BraidWord n} (s : State u) (j k : Fin u.length) (value : Bool) :
    (setState s j value).bits k = if k = j ∧ free u s.color j = true then value else s.bits k := by
  by_cases same : k = j
  · subst k
    by_cases allowed : free u s.color j = true
    · rw [setState_bits_at _ _ _ allowed, ite_eq_left ⟨rfl,allowed⟩]
    · simp [setState, allowed]
  · rw [setState_bits_other _ _ same, ite_eq_right (fun h => same h.1)]

variable (i : Fin n) (sign : Sign) (w : BraidWord n)

private theorem unchanged_prefix_at_tail (s : PairState i sign w) (j : Fin w.length) (value : Bool) :
    (setState s j.succ.succ value).bits (positiveIndex sign) = s.bits (positiveIndex sign) ∧
      (setState s j.succ.succ value).bits (negativeIndex sign) = s.bits (negativeIndex sign) :=
  ⟨setState_bits_other _ _ (Ne.symm (tail_ne_positive sign j)),setState_bits_other _ _ (Ne.symm (tail_ne_negative sign j))⟩

theorem set_tail_through {s : PairState i sign w} (hs : Through i sign w s) (j : Fin w.length) (value : Bool) :
    Through i sign w (setState s j.succ.succ value) := by
  obtain ⟨p,q⟩ := unchanged_prefix_at_tail i sign w s j value
  have atPrefix := (vertical_iff_bits sign s.bits).mp hs
  exact (vertical_iff_bits sign _).mpr ⟨p.trans atPrefix.1,q.trans atPrefix.2⟩

theorem set_tail_cap {s : PairState i sign w} (hs : DoubleCap i sign w s) (j : Fin w.length) (value : Bool) :
    DoubleCap i sign w (setState s j.succ.succ value) := by
  obtain ⟨p,q⟩ := unchanged_prefix_at_tail i sign w s j value
  have atPrefix := (cap_iff_bits sign s.bits).mp hs
  exact (cap_iff_bits sign _).mpr ⟨p.trans atPrefix.1,q.trans atPrefix.2⟩

theorem set_tail_upper {s : PairState i sign w} (hs : Upper i sign w s) (j : Fin w.length) (value : Bool) :
    Upper i sign w (setState s j.succ.succ value) := by
  obtain ⟨p,q⟩ := unchanged_prefix_at_tail i sign w s j value
  have atPrefix := (upper_iff_bits sign s.bits).mp hs
  exact (upper_iff_bits sign _).mpr ⟨p.trans atPrefix.1,q.trans atPrefix.2⟩

private theorem tail_code_update (s : PairState i sign w) (j k : Fin w.length) (value : Bool) :
    tailBits (setState s j.succ.succ value).bits k =
      if k = j ∧ free (pairWord i sign w) s.color j.succ.succ = true then value else tailBits s.bits k := by
  unfold tailBits
  rw [at_update]
  have same : k.succ.succ = j.succ.succ ↔ k = j := by
    constructor
    · intro h
      apply Fin.ext
      have val := congrArg Fin.val h
      change k.val+2 = j.val+2 at val
      omega
    · intro h; rw [h]
  simp only [same]

private theorem color_test (s : PairState i sign w) (j : Fin w.length) :
    free (pairWord i sign w) s.color j.succ.succ = true ↔
      s.color (j.val+2,w[j.val].index.val) = s.color (j.val+2+1,w[j.val].index.val+1) := by
  have accepts := ((coloring_iff_rows _ _ _).mp s.colored).2 j.succ.succ
  exact free_iff_all_equal _ _ _ accepts

theorem forgetThrough_free (s : PairState i sign w) (hv : Through i sign w s) (j : Fin w.length) :
    free w (forgetThrough i sign w s hv).color j = free (pairWord i sign w) s.color j.succ.succ := by
  apply Bool.eq_iff_iff.mpr
  have accepts := ((coloring_iff_rows _ _ _).mp (forgetThrough i sign w s hv).colored).2 j
  rw [free_iff_all_equal _ _ _ accepts, color_test]
  have row := j.isLt
  have col := w[j.val].index.isLt
  rw [forgetThrough_rowColor i sign w s hv _ _ (by omega) (by omega),
    forgetThrough_rowColor i sign w s hv _ _ (by omega) (by omega),
    show j.val+1+2 = j.val+2+1 by omega]

theorem removeCircle_free (s : PairState i sign w) (hc : DoubleCap i sign w s) (j : Fin w.length) :
    free (pairWord i sign w) (removeCircle i sign w s hc).color j.succ.succ =
      free (pairWord i sign w) s.color j.succ.succ := by
  apply Bool.eq_iff_iff.mpr
  rw [color_test, color_test]
  have row := j.isLt
  have col := w[j.val].index.isLt
  rw [removeCircle_tail i sign w s hc _ _ (by omega) (by simp <;> omega) (by omega),
    removeCircle_tail i sign w s hc _ _ (by omega) (by simp <;> omega) (by omega)]

/-- The deletion chart in the through sector commutes with suffix updates. -/
theorem forgetThrough_set_tail (s : PairState i sign w) (hv : Through i sign w s) (j : Fin w.length) (value : Bool) :
    forgetThrough i sign w (setState s j.succ.succ value) (set_tail_through i sign w hv j value) =
      setState (forgetThrough i sign w s hv) j value := by
  apply BarNatanBasepointCube.ext_by_grid
  · funext k
    rw [forgetThrough_bits, tail_code_update, at_update, forgetThrough_free, forgetThrough_bits]
  · intro x hx
    rw [setState_color, forgetThrough_color i sign w _ _ hx, forgetThrough_color i sign w s hv hx, setState_color]

/-- Removing the interior circle commutes with suffix updates. -/
theorem removeCircle_set_tail (s : PairState i sign w) (hc : DoubleCap i sign w s) (j : Fin w.length) (value : Bool) :
    removeCircle i sign w (setState s j.succ.succ value) (set_tail_cap i sign w hc j value) =
      setState (removeCircle i sign w s hc) j.succ.succ value := by
  let left := removeCircle i sign w (setState s j.succ.succ value) (set_tail_cap i sign w hc j value)
  let right := setState (removeCircle i sign w s hc) j.succ.succ value
  have leftUpper : Upper i sign w left := removeCircle_upper _ _ _ _ _
  have rightUpper : Upper i sign w right := set_tail_upper _ _ _ (removeCircle_upper _ _ _ _ _) j value
  apply State.ext_by_bits_color
  · have tail : tailBits left.bits = tailBits right.bits := by
      funext k
      change tailBits (upperBits (tailBits (setState s j.succ.succ value).bits)) k = tailBits right.bits k
      rw [tailBits_upper, tail_code_update]
      change _ = tailBits (setState (removeCircle i sign w s hc) j.succ.succ value).bits k
      rw [tail_code_update, removeCircle_free, removeCircle_bits, tailBits_upper]
    exact leftUpper.trans ((congrArg upperBits tail).trans rightUpper.symm)
  · rw [setState_color]
    exact removeCircle_color_congr i sign w _ _ (setState_color _ _ _)

private theorem upper_edge_first (s : PairState i sign w) (hu : Upper i sign w s) {e : Edge}
    (edge : e ∈ rowEdges 0 i (upperFirst sign)) : Connected (closedEdges (rows (pairWord i sign w) s.bits)) e.1 e.2 := by
  rw [show s.bits = upperBits (tailBits s.bits) from hu, rows_upper]
  apply Connected.edge
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨((i,upperFirst sign),0),by simp [block,List.zipIdx_cons],edge⟩

private theorem upper_edge_second (s : PairState i sign w) (hu : Upper i sign w s) {e : Edge}
    (edge : e ∈ rowEdges 1 i (upperSecond sign)) : Connected (closedEdges (rows (pairWord i sign w) s.bits)) e.1 e.2 := by
  rw [show s.bits = upperBits (tailBits s.bits) from hu, rows_upper]
  apply Connected.edge
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨((i,upperSecond sign),1),by simp [block,List.zipIdx_cons],edge⟩

/-- In the upper sector the negative crossing can always be lowered to create the circle. -/
theorem upper_free_negative (s : PairState i sign w) (hu : Upper i sign w s) :
    free (pairWord i sign w) s.color (negativeIndex sign) = true := by
  have accepts := ((coloring_iff_rows _ _ _).mp s.colored).2 (negativeIndex sign)
  apply (free_iff_all_equal _ _ _ accepts).mpr
  cases sign with
  | positive =>
    change s.color (1,i.val) = s.color (2,i.val+1)
    have cup := s.colored (upper_edge_first i .positive w s hu
      (e := ((1,i.val),(1,i.val+1))) (by simp [rowEdges,upperFirst]))
    have through := s.colored (upper_edge_second i .positive w s hu
      (vertical_edge 1 i (i.val+1) i.isLt))
    exact cup.trans through
  | negative =>
    change s.color (0,i.val) = s.color (1,i.val+1)
    have through := s.colored (upper_edge_first i .negative w s hu
      (vertical_edge 0 i i.val (Nat.le_of_lt i.isLt)))
    have cap := s.colored (upper_edge_second i .negative w s hu
      (e := ((1,i.val),(1,i.val+1))) (by simp [rowEdges,upperSecond,upperFirst,Sign.flip]))
    exact through.trans cap

theorem upper_predecessor_cap (s : PairState i sign w) (hu : Upper i sign w s) :
    DoubleCap i sign w (setState s (negativeIndex sign) false) := by
  have unchanged := setState_bits_other s false (positive_ne_negative sign)
  have neg := setState_bits_at s (negativeIndex sign) false (upper_free_negative i sign w s hu)
  exact (cap_iff_bits sign _).mpr ⟨unchanged.trans ((upper_iff_bits sign _).mp hu).1,neg⟩

/-- The chosen predecessor recovers the upper state when its circle is forgotten. -/
theorem upper_predecessor_recover (s : PairState i sign w) (hu : Upper i sign w s) :
    removeCircle i sign w (setState s (negativeIndex sign) false) (upper_predecessor_cap i sign w s hu) = s := by
  apply State.ext_by_bits_color
  · rw [removeCircle_bits]
    replace hu : s.bits = upperBits (tailBits s.bits) := hu
    conv => rhs; rw [hu]
    congr 1
    funext j
    exact setState_bits_other s false (tail_ne_negative sign j)
  · exact removeCircle_recovers_color i sign w _ hu (setState_color _ _ _)

end

end Jones.Khovanov.BarNatanReidemeisterTwo
