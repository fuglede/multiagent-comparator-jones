import Proofs.JonesSecondMoment

/-!
# Second Jones moment from pairs of crossing deletions

For a fixed unsigned knot order, keep the pairs of crossing positions
whose double deletion gives a knot. The signed pair sum weights each
pair by the product of its two signs. The second Jones moment differs
between signings by minus twenty-four times the difference of these sums.
-/

namespace Jones

open CoxeterBraid

private def pairRows (front : List (Fin n)) : List (Fin n) → List (List Bool)
  | [] => []
  | i :: back => knotDeletionFlags front back :: pairRows (front ++ [i]) back

/-- Row `i` flags exactly the positions after `i` whose deletion together
with `i` gives a knot closure. The rows depend only on the unsigned order. -/
def knotPairFlags (order : List (Fin n)) : List (List Bool) := pairRows [] order

/-- Sum the products of the two signs at the flagged pairs. -/
def signedPairSum : List (List Bool) → List Sign → Int
  | row :: rows, s :: signs => s.exponent * signedFlagSum row signs + signedPairSum rows signs
  | _, _ => 0

private def rowScore (earlier : List (Fin n)) (w : BraidWord n) : Int :=
  signedFlagSum (knotDeletionFlags earlier (w.map Crossing.index)) (w.map Crossing.sign)

private theorem rowScore_cons (earlier : List (Fin n)) (c : Crossing n) (w : BraidWord n) :
    rowScore earlier (c :: w) =
      (if ClosurePermutation.cycleCount (earlier ++ w.map Crossing.index) == 1 then c.sign.exponent else 0) +
        rowScore (earlier ++ [c.index]) w := by
  simp only [rowScore, List.map_cons, knotDeletionFlags, signedFlagSum,
    ClosurePermutation.cycleCountByUnion_eq]

private theorem rowScore_switch (earlier : List (Fin n)) (front back : BraidWord n) (i : Fin n) (s t : Sign) :
    rowScore earlier (front ++ ⟨i,s⟩ :: back) - rowScore earlier (front ++ ⟨i,t⟩ :: back) =
      (s.exponent - t.exponent) *
        (if ClosurePermutation.cycleCount (earlier ++ (front ++ back).map Crossing.index) == 1 then 1 else 0) := by
  induction front generalizing earlier with
  | nil =>
    simp only [List.nil_append, rowScore_cons]
    split <;> simp_all <;> omega
  | cons c front ih =>
    have tail := ih (earlier ++ [c.index])
    simp only [List.cons_append, rowScore_cons, List.map_append, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append] at tail ⊢
    omega

private def pairScore (earlier : List (Fin n)) (w : BraidWord n) : Int :=
  signedPairSum (pairRows earlier (w.map Crossing.index)) (w.map Crossing.sign)

private theorem pairScore_cons (earlier : List (Fin n)) (c : Crossing n) (w : BraidWord n) :
    pairScore earlier (c :: w) = c.sign.exponent * rowScore earlier w + pairScore (earlier ++ [c.index]) w := rfl

private theorem pairScore_switch (earlier : List (Fin n)) (front back : BraidWord n) (i : Fin n) (s t : Sign) :
    pairScore earlier (front ++ ⟨i,s⟩ :: back) - pairScore earlier (front ++ ⟨i,t⟩ :: back) =
      (s.exponent - t.exponent) * rowScore earlier (front ++ back) := by
  induction front generalizing earlier with
  | nil =>
    simp only [List.nil_append, pairScore_cons]
    rw [Int.sub_mul]
    omega
  | cons c front ih =>
    have row := rowScore_switch earlier front back i s t
    have tail := ih (earlier ++ [c.index])
    have first : c.sign.exponent * rowScore earlier (front ++ ⟨i,s⟩ :: back) -
        c.sign.exponent * rowScore earlier (front ++ ⟨i,t⟩ :: back) =
      (s.exponent - t.exponent) *
        (if ClosurePermutation.cycleCount (earlier ++ (front ++ back).map Crossing.index) == 1 then
          c.sign.exponent else 0) := by
      rw [← Int.mul_sub, row]
      split <;> simp [Int.mul_comm]
    simp only [List.cons_append, pairScore_cons, rowScore_cons, Int.mul_add]
    omega

private def adjustedMoment (w : BraidWord n) : Int := jonesSecondMoment ⟨n,w⟩ + 24 * pairScore [] w

private theorem adjustedMoment_switch (front back : BraidWord n) (i : Fin n) (s t : Sign)
    (knot : IsKnot ⟨n,front ++ ⟨i,s⟩ :: back⟩) :
    adjustedMoment (front ++ ⟨i,s⟩ :: back) = adjustedMoment (front ++ ⟨i,t⟩ :: back) := by
  have two := closureCount_delete_crossing front back ⟨i,s⟩ knot
  rw [closureCount_eq_cycleCount] at two
  have moments := jonesSecondMoment_change_sign front back i s t knot
  rw [firstMomentByDeletion_eq_six_mul_signedFlagSum _ two] at moments
  change _ = -4 * (s.exponent - t.exponent) * (6 * rowScore [] (front ++ back)) at moments
  have pairs := pairScore_switch [] front back i s t
  have scale (a b : Int) : -4 * a * (6*b) = -24*(a*b) := by
    calc
      _ = (-4*6)*(a*b) := by ac_rfl
      _ = _ := rfl
  rw [scale] at moments
  unfold adjustedMoment
  omega

private theorem adjustedMoment_eq_of_indices (front u v : BraidWord n)
    (same : u.map Crossing.index = v.map Crossing.index) (knot : IsKnot ⟨n,front ++ u⟩) :
    adjustedMoment (front ++ u) = adjustedMoment (front ++ v) := by
  induction u generalizing front v with
  | nil => rw [List.map_eq_nil_iff.mp same.symm]
  | cons c u ih =>
    cases v with
    | nil => simp at same
    | cons d v =>
      obtain ⟨i,s⟩ := c
      obtain ⟨j,t⟩ := d
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨equal,same⟩ := same
      change i = j at equal
      subst j
      have step := adjustedMoment_switch front u i s t knot
      have modified : IsKnot ⟨n,(front ++ [⟨i,t⟩]) ++ u⟩ := by
        simpa only [IsKnot, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] using knot
      have rest := ih (front ++ [⟨i,t⟩]) v same modified
      simp only [List.append_assoc, List.cons_append, List.nil_append] at rest
      exact step.trans rest

/-- A fixed unsigned knot order determines the offset between the second
Jones moment and minus twenty-four times the signed pair sum. -/
theorem jonesSecondMoment_sub_eq_signedPairSum {u v : BraidWord n}
    (same : u.map Crossing.index = v.map Crossing.index) (knot : IsKnot ⟨n,u⟩) :
    jonesSecondMoment ⟨n,u⟩ - jonesSecondMoment ⟨n,v⟩ =
      -24 * (signedPairSum (knotPairFlags (u.map Crossing.index)) (u.map Crossing.sign) -
        signedPairSum (knotPairFlags (u.map Crossing.index)) (v.map Crossing.sign)) := by
  have equal := adjustedMoment_eq_of_indices [] u v same knot
  simp only [List.nil_append, adjustedMoment, pairScore] at equal
  rw [← same] at equal
  unfold knotPairFlags
  omega

theorem signedPairSum_eq_of_unit {u v : BraidWord n}
    (same : u.map Crossing.index = v.map Crossing.index) (knot : IsKnot ⟨n,u⟩)
    (unitU : jonesCoefficient ⟨n,u⟩ = oneCoefficient) (unitV : jonesCoefficient ⟨n,v⟩ = oneCoefficient) :
    signedPairSum (knotPairFlags (u.map Crossing.index)) (u.map Crossing.sign) =
      signedPairSum (knotPairFlags (u.map Crossing.index)) (v.map Crossing.sign) := by
  have difference := jonesSecondMoment_sub_eq_signedPairSum same knot
  rw [jonesSecondMoment_of_unit unitU, jonesSecondMoment_of_unit unitV] at difference
  omega

private def oppositeInRow (s : Sign) : List Bool → List Sign → Nat
  | keep :: flags, t :: signs => (if keep && (s != t) then 1 else 0) + oppositeInRow s flags signs
  | _, _ => 0

/-- Count flagged pairs whose two crossing signs are opposite. -/
def oppositePairCount : List (List Bool) → List Sign → Nat
  | row :: rows, s :: signs => oppositeInRow s row signs + oppositePairCount rows signs
  | _, _ => 0

private theorem signedRow_eq_positive_sub_opposites (s : Sign) (row : List Bool) (signs : List Sign) :
    s.exponent * signedFlagSum row signs = signedFlagSum row (List.replicate signs.length .positive) -
      2 * (oppositeInRow s row signs : Int) := by
  induction row generalizing signs with
  | nil => cases signs <;> simp [signedFlagSum, oppositeInRow]
  | cons keep row ih =>
    cases signs with
    | nil => simp [signedFlagSum, oppositeInRow]
    | cons t signs =>
      simp only [signedFlagSum, oppositeInRow, List.length_cons, List.replicate_succ, Int.natCast_add,
        Int.mul_add, ih]
      cases keep <;> cases s <;> cases t <;> simp [Sign.exponent] <;> omega

theorem signedPairSum_eq_positive_sub_opposites (flags : List (List Bool)) (signs : List Sign) :
    signedPairSum flags signs = signedPairSum flags (List.replicate signs.length .positive) -
      2 * (oppositePairCount flags signs : Int) := by
  induction flags generalizing signs with
  | nil => cases signs <;> simp [signedPairSum, oppositePairCount]
  | cons row rows ih =>
    cases signs with
    | nil => simp [signedPairSum, oppositePairCount]
    | cons s signs =>
      simp only [signedPairSum, oppositePairCount, List.length_cons, List.replicate_succ,
        Int.natCast_add, show Sign.positive.exponent = 1 from rfl, Int.one_mul]
      rw [signedRow_eq_positive_sub_opposites s row signs, ih signs]
      omega

/-- Changing the number of opposite-sign flagged pairs by one changes the
second Jones moment by forty-eight in the bracket variable. -/
theorem jonesSecondMoment_sub_eq_oppositePairCount {u v : BraidWord n}
    (same : u.map Crossing.index = v.map Crossing.index) (knot : IsKnot ⟨n,u⟩) :
    jonesSecondMoment ⟨n,u⟩ - jonesSecondMoment ⟨n,v⟩ =
      48 * ((oppositePairCount (knotPairFlags (u.map Crossing.index)) (u.map Crossing.sign) : Int) -
        (oppositePairCount (knotPairFlags (u.map Crossing.index)) (v.map Crossing.sign) : Int)) := by
  have size := congrArg List.length same
  simp only [List.length_map] at size
  rw [jonesSecondMoment_sub_eq_signedPairSum same knot,
    signedPairSum_eq_positive_sub_opposites _ (u.map Crossing.sign),
    signedPairSum_eq_positive_sub_opposites _ (v.map Crossing.sign)]
  simp only [List.length_map, size]
  omega

theorem oppositePairCount_eq_of_unit {u v : BraidWord n}
    (same : u.map Crossing.index = v.map Crossing.index) (knot : IsKnot ⟨n,u⟩)
    (unitU : jonesCoefficient ⟨n,u⟩ = oneCoefficient) (unitV : jonesCoefficient ⟨n,v⟩ = oneCoefficient) :
    oppositePairCount (knotPairFlags (u.map Crossing.index)) (u.map Crossing.sign) =
      oppositePairCount (knotPairFlags (u.map Crossing.index)) (v.map Crossing.sign) := by
  have difference := jonesSecondMoment_sub_eq_oppositePairCount same knot
  rw [jonesSecondMoment_of_unit unitU, jonesSecondMoment_of_unit unitV] at difference
  omega

end Jones
