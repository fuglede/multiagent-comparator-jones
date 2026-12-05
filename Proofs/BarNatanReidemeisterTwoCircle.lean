import Proofs.BarNatanReidemeisterTwoCodes
import Proofs.BarNatanBasepointGeometry
import Proofs.SmoothingBlockColors

/-! Enhanced states in the upper and double cap–cup sectors. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open ComponentGraph ConcreteCube ChainBasis ResolutionComponents SmoothingBlockReduction
open CutPermutation (Coloring)
open BarNatanBasepointCube
open ReidemeisterTwoSmoothing (block capDiagram bothCaps bothCaps_marker)

noncomputable section

variable {n : Nat} (i : Fin n) (sign : Sign) (w : BraidWord n)

private abbrev upperBlock := block i (upperFirst sign) (upperSecond sign)
private abbrev capBlock := block i Routing.capCup Routing.capCup

private def upperReduction : Reduction (upperBlock i sign) (capDiagram i) 0 :=
  match sign with
  | .positive => ReidemeisterTwoSmoothing.capThenVertical i
  | .negative => ReidemeisterTwoSmoothing.verticalThenCap i

abbrev PairState := State (pairWord i sign w)

/-- The state lies in the sector with the two leading bits set to one. -/
def Upper (s : PairState i sign w) : Prop := s.bits = upperBits (tailBits s.bits)

/-- The state has cap–cup smoothings at both of the cancelling crossings. -/
def DoubleCap (s : PairState i sign w) : Prop := s.bits = capBits sign (tailBits s.bits)

private theorem upper_colored (s : PairState i sign w) (upper : Upper i sign w s) :
    Coloring (closedEdges (upperBlock i sign ++ rows w (tailBits s.bits))) s.color := by
  have h := s.colored
  rw [show s.bits = upperBits (tailBits s.bits) from upper, rows_upper] at h
  exact h

private theorem caps_colored (s : PairState i sign w) (caps : DoubleCap i sign w s) :
    Coloring (closedEdges (capBlock i ++ rows w (tailBits s.bits))) s.color := by
  have h := s.colored
  rw [show s.bits = capBits sign (tailBits s.bits) from caps, rows_cap] at h
  exact h

private def addColor (s : PairState i sign w) (extra : Bool) : Vertex → Bool :=
  (bothCaps i).copyWithCircle (upperBlock i sign) s.color extra

private def removeColor (s : PairState i sign w) : Vertex → Bool :=
  (upperReduction i sign).copyColor (capBlock i) s.color

private theorem addColor_colored (s : PairState i sign w) (upper : Upper i sign w s) (extra : Bool) :
    Coloring (closedEdges (rows (pairWord i sign w) (capBits sign (tailBits s.bits)))) (addColor i sign w s extra) := by
  rw [rows_cap]
  exact (upperReduction i sign).copyWithCircle_colored (bothCaps i) _ (upper_colored i sign w s upper) extra

private theorem removeColor_colored (s : PairState i sign w) (caps : DoubleCap i sign w s) :
    Coloring (closedEdges (rows (pairWord i sign w) (upperBits (tailBits s.bits)))) (removeColor i sign w s) := by
  rw [rows_upper]
  exact (bothCaps i).copyColor_colored (upperReduction i sign) _ (caps_colored i sign w s caps)

/-- Insert the freely labeled interior circle and switch to the double-cap sector. -/
def addCircle (s : PairState i sign w) (upper : Upper i sign w s) (extra : Bool) : PairState i sign w :=
  stateOfColor (capBits sign (tailBits s.bits)) (addColor i sign w s extra) (addColor_colored i sign w s upper extra)

def removeCircle (s : PairState i sign w) (caps : DoubleCap i sign w s) : PairState i sign w :=
  stateOfColor (upperBits (tailBits s.bits)) (removeColor i sign w s) (removeColor_colored i sign w s caps)

@[simp] theorem addCircle_bits (s : PairState i sign w) (upper : Upper i sign w s) (extra : Bool) :
    (addCircle i sign w s upper extra).bits = capBits sign (tailBits s.bits) := rfl

@[simp] theorem removeCircle_bits (s : PairState i sign w) (caps : DoubleCap i sign w s) :
    (removeCircle i sign w s caps).bits = upperBits (tailBits s.bits) := rfl

@[simp] theorem addCircle_caps (s : PairState i sign w) (upper : Upper i sign w s) (extra : Bool) :
    DoubleCap i sign w (addCircle i sign w s upper extra) := by simp [DoubleCap]

@[simp] theorem removeCircle_upper (s : PairState i sign w) (caps : DoubleCap i sign w s) :
    Upper i sign w (removeCircle i sign w s caps) := by simp [Upper]

private theorem addCircle_color (s : PairState i sign w) (upper : Upper i sign w s) (extra : Bool)
    {x : Vertex} (hx : x ∈ closedVertices n (pairWord i sign w).length) :
    (addCircle i sign w s upper extra).color x = addColor i sign w s extra x := by
  have markX : addColor i sign w s extra mark = true := by
    change addColor i sign w s extra (0,0) = true
    rw [addColor, Reduction.copyWithCircle_top _ _ _ _ (Nat.zero_le n)]
    exact s.marked
  have h := stateOfColor_relabeled (original (pairWord i sign w)) ⟨x,hx⟩
    (capBits sign (tailBits s.bits)) (addColor i sign w s extra) (addColor_colored i sign w s upper extra) markX
  rw [relabeled_original] at h
  exact h

private theorem removeCircle_color (s : PairState i sign w) (caps : DoubleCap i sign w s)
    {x : Vertex} (hx : x ∈ closedVertices n (pairWord i sign w).length) :
    (removeCircle i sign w s caps).color x = removeColor i sign w s x := by
  have markX : removeColor i sign w s mark = true := by
    change removeColor i sign w s (0,0) = true
    rw [removeColor, Reduction.copyColor_top _ _ _ (Nat.zero_le n)]
    exact s.marked
  have h := stateOfColor_relabeled (original (pairWord i sign w)) ⟨x,hx⟩
    (upperBits (tailBits s.bits)) (removeColor i sign w s) (removeColor_colored i sign w s caps) markX
  rw [relabeled_original] at h
  exact h

/-- The extra free label is read on either vertex of the internal circle. -/
def interiorLabel (s : PairState i sign w) : Bool := s.color (1,i.val)

private theorem marker_grid : (1,i.val) ∈ closedVertices n (pairWord i sign w).length := by
  have h := i.isLt
  exact mem_closedVertices.mpr ⟨by simp,by omega⟩

@[simp] theorem addCircle_label (s : PairState i sign w) (upper : Upper i sign w s) (extra : Bool) :
    interiorLabel i sign w (addCircle i sign w s upper extra) = extra := by
  unfold interiorLabel
  rw [addCircle_color i sign w s upper extra (marker_grid i sign w)]
  exact (bothCaps i).copyWithCircle_at_marker _ _ (bothCaps_marker i 0 (by decide))

private theorem size_caps (bits : Fin w.length → Bool) :
    (capBlock i).length + (rows w bits).length = (pairWord i sign w).length := by simp [rows]; omega

private theorem size_upper (bits : Fin w.length → Bool) :
    (upperBlock i sign).length + (rows w bits).length = (pairWord i sign w).length := by simp [rows]; omega

theorem removeCircle_tail (s : PairState i sign w) (caps : DoubleCap i sign w s) (r j : Nat)
    (hr : 2 ≤ r) (hr' : r ≤ (pairWord i sign w).length) (hj : j ≤ n) :
    (removeCircle i sign w s caps).color (r,j) = s.color (r,j) := by
  rw [removeCircle_color i sign w s caps (mem_closedVertices.mpr ⟨hr',hj⟩), removeColor]
  have row : r = (upperBlock i sign).length + (r-2) := by change r = 2 + (r-2); omega
  conv => lhs; rw [row]
  rw [Reduction.copyColor_tail _ _ _ _ hj]
  exact congrArg (fun k => s.color (k,j)) (show (capBlock i).length+(r-2) = r from row.symm)

theorem removeCircle_color_congr {s t : PairState i sign w} (hs : DoubleCap i sign w s) (ht : DoubleCap i sign w t)
    (agree : s.color = t.color) : (removeCircle i sign w s hs).color = (removeCircle i sign w t ht).color := by
  funext x
  by_cases hx : x ∈ closedVertices n (pairWord i sign w).length
  · rw [removeCircle_color i sign w s hs hx, removeCircle_color i sign w t ht hx, removeColor, removeColor, agree]
  · rw [State.padding _ _ hx, State.padding _ _ hx]

theorem removeCircle_recovers_color {s t : PairState i sign w} (hs : DoubleCap i sign w s) (ht : Upper i sign w t)
    (agree : s.color = t.color) : (removeCircle i sign w s hs).color = t.color := by
  funext x
  by_cases hx : x ∈ closedVertices n (pairWord i sign w).length
  · rw [removeCircle_color i sign w s hs hx, removeColor, agree]
    exact (upperReduction i sign).copyColor_self (rows w (tailBits t.bits)) (left := capBlock i) rfl
      (upper_colored i sign w t ht) (by rwa [size_upper])
  · rw [State.padding _ _ hx, State.padding _ _ hx]

@[simp] theorem remove_addCircle (s : PairState i sign w) (upper : Upper i sign w s) (extra : Bool) :
    removeCircle i sign w (addCircle i sign w s upper extra) (addCircle_caps i sign w s upper extra) = s := by
  apply State.ext_by_bits_color
  · simp only [removeCircle_bits, addCircle_bits, tailBits_cap]
    exact upper.symm
  · funext x
    by_cases hx : x ∈ closedVertices n (pairWord i sign w).length
    · rw [removeCircle_color i sign w _ _ hx]
      exact (upperReduction i sign).forget_copiedCircle (bothCaps i) _ (upper_colored i sign w s upper) extra
        (fun x h => addCircle_color i sign w s upper extra
          ((congrArg (fun m => x ∈ closedVertices n m) (size_caps i sign w (tailBits s.bits))).mp h))
        (by simpa only [size_upper] using hx)
    · rw [State.padding _ _ hx, s.padding _ hx]

@[simp] theorem add_removeCircle (s : PairState i sign w) (caps : DoubleCap i sign w s) :
    addCircle i sign w (removeCircle i sign w s caps) (removeCircle_upper i sign w s caps) (interiorLabel i sign w s) = s := by
  apply State.ext_by_bits_color
  · simp only [addCircle_bits, removeCircle_bits, tailBits_upper]
    exact caps.symm
  · funext x
    by_cases hx : x ∈ closedVertices n (pairWord i sign w).length
    · rw [addCircle_color i sign w _ _ _ hx]
      exact (upperReduction i sign).recover_copiedCircle (bothCaps i) _ (caps_colored i sign w s caps)
        (fun _ h => removeCircle_color i sign w s caps (by simpa only [size_upper] using h))
        ((congrArg (fun m => (1,i.val) ∈ closedVertices n m) (size_caps i sign w (tailBits s.bits))).mpr (marker_grid i sign w))
        (bothCaps_marker i 0 (by decide))
        ((congrArg (fun m => x ∈ closedVertices n m) (size_caps i sign w (tailBits s.bits))).mpr hx)
    · rw [State.padding _ _ hx, s.padding _ hx]

/-- Inserting the interior circle with label 1 keeps the upper-sector
quantum degree. Inserting X lowers it by two. -/
theorem addCircle_quantum (s : PairState i sign w) (upper : Upper i sign w s) (extra : Bool) :
    (addCircle i sign w s upper extra).bidegree.2 = s.bidegree.2 - (if extra then 2 else 0) := by
  rw [← quantumDegreeAt_original (addCircle i sign w s upper extra), ← quantumDegreeAt_original s,
    quantumDegreeAt_totalWeight, quantumDegreeAt_totalWeight, relabeled_original, relabeled_original]
  have heightCap : (addCircle i sign w s upper extra).height = codeHeight (tailBits s.bits)+1 := height_cap sign (tailBits s.bits)
  have heightUpper : s.height = codeHeight (tailBits s.bits)+2 := by
    change codeHeight s.bits = _
    conv => lhs; rw [show s.bits = upperBits (tailBits s.bits) from upper]
    exact height_upper _
  rw [heightCap, heightUpper, quantumShift_prefix, quantumShift_prefix]
  have weight := (upperReduction i sign).totalWeight_copyWithCircle (bothCaps i) _
    (v := (addCircle i sign w s upper extra).color) (upper_colored i sign w s upper) extra
    (fun x hx => addCircle_color i sign w s upper extra
      ((congrArg (fun m => x ∈ closedVertices n m) (size_caps i sign w (tailBits s.bits))).mp hx))
  rw [← rows_upper i sign w (tailBits s.bits), ← rows_cap i sign w (tailBits s.bits)] at weight
  have rs : rows (pairWord i sign w) s.bits = rows (pairWord i sign w) (upperBits (tailBits s.bits)) := congrArg (rows _) upper
  rw [addCircle_bits, rs]
  change quantumShift w (codeHeight (tailBits s.bits)) + (1:Int) - 1 +
    (ResolutionLabelDegree.totalWeight (closedComponents (rows (pairWord i sign w) (capBits sign (tailBits s.bits))))
      (addCircle i sign w s upper extra).color + 1) =
    quantumShift w (codeHeight (tailBits s.bits)) + (2:Int) - 1 +
    (ResolutionLabelDegree.totalWeight (closedComponents (rows (pairWord i sign w) (upperBits (tailBits s.bits)))) s.color + 1) - _
  rw [weight]
  cases extra <;> simp [ResolutionLabelDegree.labelWeight] <;> omega
open BarNatanLocalAlgebra (changeBasis)

/-- The basis-change tensor gains exactly the local factor for the new circle. -/
theorem addCircle_coefficient {s t : PairState i sign w} (hs : Upper i sign w s) (ht : Upper i sign w t)
    (bits : s.bits = t.bits) (a b : Bool) :
    BarNatanBasisChange.coefficient (addCircle i sign w s hs a).labels (addCircle i sign w t ht b).labels =
      (BarNatanBasisChange.coefficient s.labels t.labels && changeBasis a b) := by
  have tAtS : t.labels.map Prod.fst = closedComponents (rows (pairWord i sign w) s.bits) :=
    bits.symm ▸ ((mem_labelings_iff _ _).mp t.valid).1
  have newBits : (addCircle i sign w s hs a).bits = (addCircle i sign w t ht b).bits :=
    congrArg (fun code => capBits sign (tailBits code)) bits
  have newT : (addCircle i sign w t ht b).labels.map Prod.fst =
      closedComponents (rows (pairWord i sign w) (addCircle i sign w s hs a).bits) :=
    newBits.symm ▸ ((mem_labelings_iff _ _).mp (addCircle i sign w t ht b).valid).1
  have restColored : Coloring (closedEdges (upperBlock i sign ++ rows w (tailBits s.bits))) t.color := by
    rw [bits]; exact upper_colored i sign w t ht
  have new_grid (x : Vertex) (hx : x ∈ closedVertices n ((capBlock i).length+(rows w (tailBits s.bits)).length)) :
      x ∈ closedVertices n (pairWord i sign w).length :=
    (congrArg (fun m => x ∈ closedVertices n m) (size_caps i sign w (tailBits s.bits))).mp hx
  have agreeT (x : Vertex) (hx : x ∈ closedVertices n ((capBlock i).length+(rows w (tailBits s.bits)).length)) :
      (addCircle i sign w t ht b).color x = (bothCaps i).copyWithCircle (upperBlock i sign) t.color b x :=
    addCircle_color i sign w t ht b (new_grid x hx)
  have transfer := (upperReduction i sign).copyWithCircle_relation (bothCaps i) _ (upper_colored i sign w s hs)
    restColored a b (fun x hx => addCircle_color i sign w s hs a (new_grid x hx))
    agreeT (fun l r => changeBasis l r = true)
  apply Bool.eq_iff_iff.mpr
  rw [coefficient_grid_iff _ ((mem_labelings_iff _ _).mp (addCircle i sign w s hs a).valid).1 newT,
    Bool.and_eq_true, coefficient_grid_iff _ ((mem_labelings_iff _ _).mp s.valid).1 tAtS]
  rw [addCircle_bits, rows_cap i sign w, show s.bits = upperBits (tailBits s.bits) from hs, rows_upper i sign w]
  simp only [tailBits_upper, List.length_append]
  exact transfer

end

end Jones.Khovanov.BarNatanReidemeisterTwo
