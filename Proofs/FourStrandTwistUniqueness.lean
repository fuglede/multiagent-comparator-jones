import Proofs.FourStrandRotation

/-!
# Uniqueness in a four-strand full-twist family

Using the Jones trace equation at two reciprocal positive parameters
and the folded reciprocity excludes both possible sums of writhe for
two unit-Jones members of the same full-twist family.
-/

namespace Jones.TL₄

open Lean.Grind

private def scalarAtFour : Rat := 341/16
private def weightAtFour : Rat := 21/4

private theorem largeParameter (x : Rat) (hx : 4 ≤ x) :
    x^2-1 ≠ 0 ∧ 0 < x^3 ∧ x^3*(1+x^2) < 1+x^2+x^4+x^6+x^8 := by
  have xPos : 0 < x := by grind
  have xSqPos : 0 < x^2 := Rat.pow_pos xPos
  have xCubedPos : 0 < x^3 := Rat.pow_pos xPos
  have oneLt : (1 : Rat) < x := by grind
  have squaring := Rat.mul_lt_mul_of_pos_right oneLt xPos
  have xSq : 1 < x^2 := by grind
  have xCubed : 2 < x^3 := by
    have xLe := Rat.mul_lt_mul_of_pos_right xSq xPos
    grind
  have xFive : 1+x^2 < x^5 := by
    have h := Rat.mul_lt_mul_of_pos_right xCubed xSqPos
    grind
  have hMonomial : x^3*(1+x^2) < x^8 := by
    have h := Rat.mul_lt_mul_of_pos_left xFive xCubedPos
    grind
  have p4 : 0 ≤ x^4 := Rat.pow_nonneg (by grind)
  have p6 : 0 ≤ x^6 := Rat.pow_nonneg (by grind)
  refine ⟨?_, xCubedPos, ?_⟩ <;> grind

private theorem incompatible_reciprocal_twist_values
    (x c e a b a' b' : Rat) (hx : 4 ≤ x)
    (weightPositive : 0 < scalarAtFour*c*(1+e))
    (weightOrder : scalarAtFour*c*(1+e) < 5*c^2+(5/4)*e)
    (atFour : scalarAtFour+weightAtFour*a+b = 5*c*x^3)
    (twistedAtFour : scalarAtFour*x^6+weightAtFour*x^10*a+x^12*b = 5*c*x^3)
    (atQuarter : (scalarAtFour+weightAtFour*a'+b')*c*x^3 = 5/4)
    (twistedAtQuarter : (scalarAtFour*x^6+weightAtFour*x^2*a'+b')*c*x^3 = (5/4)*x^12)
    (reciprocal : x^6*b = -e*b') : False := by
  let g := 1+x^2+x^4+x^6+x^8
  obtain ⟨factor,cubePositive,gLarge⟩ := largeParameter x hx
  have forwardProduct :
      (x^2-1)*(x^10*b-scalarAtFour*x^6*(x^2+1)+5*c*x^3*g) = 0 := by
    calc
      _ = (scalarAtFour*x^6+weightAtFour*x^10*a+x^12*b-5*c*x^3) -
          x^10*(scalarAtFour+weightAtFour*a+b-5*c*x^3) := by
            clear atFour twistedAtFour atQuarter twistedAtQuarter reciprocal weightPositive weightOrder
            dsimp [g]
            grind
      _ = 0 := by rw [twistedAtFour, atFour]; grind
  have reverseProduct :
      (x^2-1)*(scalarAtFour*c*x^5*(x^2+1)-c*x^3*b'-(5/4)*x^2*g) = 0 := by
    calc
      _ = ((scalarAtFour*x^6+weightAtFour*x^2*a'+b')*c*x^3-(5/4)*x^12) -
          x^2*((scalarAtFour+weightAtFour*a'+b')*c*x^3-5/4) := by
            clear atFour twistedAtFour atQuarter twistedAtQuarter reciprocal weightPositive weightOrder forwardProduct
            dsimp [g]
            grind
      _ = 0 := by rw [twistedAtQuarter, atQuarter]; grind
  have forward := (Field.of_mul_eq_zero forwardProduct).resolve_left factor
  have reverse := (Field.of_mul_eq_zero reverseProduct).resolve_left factor
  have product : x^3*(scalarAtFour*c*(1+e)*x^3*(1+x^2)-(5*c^2+(5/4)*e)*g) = 0 := by
    calc
      _ = -c*(x^10*b-scalarAtFour*x^6*(x^2+1)+5*c*x^3*g) +
            e*x*(scalarAtFour*c*x^5*(x^2+1)-c*x^3*b'-(5/4)*x^2*g) +
            c*x^4*(x^6*b+e*b') := by
          clear atFour twistedAtFour atQuarter twistedAtQuarter reciprocal forwardProduct reverseProduct forward reverse
          grind
      _ = 0 := by rw [forward, reverse, reciprocal]; grind
  have equation := (Field.of_mul_eq_zero product).resolve_left (by grind)
  clear atFour twistedAtFour atQuarter twistedAtQuarter reciprocal forwardProduct reverseProduct forward reverse product
  change x^3*(1+x^2) < g at gLarge
  have h₁ := Rat.mul_lt_mul_of_pos_left gLarge weightPositive
  have gPos : 0 < g := by
    have xSqNonnegative : 0 ≤ x^2 := Rat.pow_nonneg (by grind)
    have sign : 0 < x^3*(1+x^2) := Rat.mul_pos cubePositive (by grind)
    grind
  have h₂ := Rat.mul_lt_mul_of_pos_right weightOrder gPos
  grind

private theorem unitJones_traceAtQuarter (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    scalarAtFour + weightAtFour*standardBurauTrace (1/4 : Rat) 4 w +
      foldedBurauTrace (1/4 : Rat) 4 w = (5/4)*(1/4 : Rat)^(-((writhe w+1)/2)) := by
  let k := (writhe w+1)/2
  have inv : (1/4 : Rat)⁻¹ = 4 := by decide +kernel
  have ht : (1/4 : Rat) ≠ 0 := by decide +kernel
  have h := SparseLaurent.evaluate_congr (1/4 : Rat)
    (congrFun (unitJones_loopWeightedTracePolynomial w knot unit))
  rw [evaluate_loopWeightedTracePolynomial _ ht] at h
  change _ = SparseLaurent.evaluate (1/4) [(-k,1),(1-k,1)] at h
  dsimp only at h
  rw [show (1/4 : Rat) + (1/4)⁻¹ + 2 = 25/4 by decide +kernel, inv,
    show (25/4 : Rat)^2-3*(25/4)+1 = scalarAtFour by decide +kernel,
    show (25/4 : Rat)-1 = weightAtFour by decide +kernel] at h
  simp only [SparseLaurent.evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.intCast_one, Rat.one_mul, Rat.add_zero, show 1-k = -k+1 by omega, Rat.zpow_add_one ht] at h
  change _ = (5/4 : Rat)*(1/4 : Rat)^(-k)
  grind

private theorem power_mul (a : Rat) (k d : Nat) : a^(k*d) = (a^d)^k := by
  induction k with
  | zero => simp [Nat.zero_mul, Rat.pow_zero]
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul, Semiring.pow_add, ih, Rat.pow_succ]

private theorem zpow_add_geometric (a : Rat) (ha : a ≠ 0) (k d : Nat) (j : Int) :
    a ^ (((k*d : Nat) : Int)+j) = (a^d)^k * a^j := by
  rw [Rat.zpow_add ha, Rat.zpow_natCast, power_mul]

private theorem zpow_sub_geometric (a : Rat) (ha : a ≠ 0) (k d : Nat) (j : Int) :
    a ^ (-((k*d : Nat) : Int)+j) = ((a^d)^k)⁻¹ * a^j := by
  rw [Rat.zpow_add ha, Rat.zpow_neg, Rat.zpow_natCast, power_mul]

private theorem four_power_ge_four (d : Nat) (pos : 0 < d) : 4 ≤ (4 : Rat)^d := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Rat.pow_succ]
  have atLeastOne (n : Nat) : 1 ≤ (4 : Rat)^n := by
    induction n with
    | zero => decide +kernel
    | succ n ih => rw [Rat.pow_succ]; grind
  have h := atLeastOne d
  grind

private theorem incompatible_unitJones_positiveFullTwists
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (d : Nat) (positive : 0 < d)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (twisted : jonesCoefficient ⟨3,addPositiveFullTwists d w⟩ = oneCoefficient)
    (c e : Rat) (weightPositive : 0 < scalarAtFour*c*(1+e))
    (weightOrder : scalarAtFour*c*(1+e) < 5*c^2+(5/4)*e)
    (atFourPower : (4 : Rat)^(-((writhe w+1)/2)) = c*((4 : Rat)^d)^3)
    (atQuarterPower : (1/4 : Rat)^(-((writhe w+1)/2))*c*((4 : Rat)^d)^3 = 1)
    (reciprocalPower : (-4 : Rat)^writhe w*((4 : Rat)^d)^6 = -e) : False := by
  let k := (writhe w+1)/2
  let x := (4 : Rat)^d
  let a := standardBurauTrace (4 : Rat) (1/4) w
  let b := foldedBurauTrace (4 : Rat) (1/4) w
  let a' := standardBurauTrace (1/4 : Rat) 4 w
  let b' := foldedBurauTrace (1/4 : Rat) 4 w
  let v := addPositiveFullTwists d w
  have knotV := (addPositiveFullTwists_isKnot_iff d w).2 knot
  have hx : 4 ≤ x := four_power_ge_four d positive
  have xPos : 0 < x := by grind
  have twistK : (writhe v+1)/2 = k + 6*(d : Int) := by
    rw [show v = addPositiveFullTwists d w from rfl, writhe_addPositiveFullTwists]
    dsimp [k]
    omega
  have twistPower (t : Rat) (ht : t ≠ 0) :
      t ^ (-((writhe v+1)/2)) = ((t^d)^6)⁻¹ * t^(-k) := by
    rw [twistK, show -(k+6*(d : Int)) = -((6*d : Nat) : Int)+(-k) by
      rw [Int.natCast_mul]
      omega, zpow_sub_geometric t ht]
  have inverseParameter : (1/4 : Rat) ^ d = x⁻¹ := by
    rw [show (1/4 : Rat) = 4⁻¹ by decide +kernel, ← Field.inv_pow]
  have powInv (j : Nat) : ((1/4 : Rat)^d)^j = (x^j)⁻¹ := by
    rw [inverseParameter, ← Field.inv_pow x j]
  have x4 : x^4*(x^4)⁻¹ = 1 := Rat.mul_inv_cancel _ (by have := Rat.pow_pos (n := 4) xPos; grind)
  have x6 : x^6*(x^6)⁻¹ = 1 := Rat.mul_inv_cancel _ (by have := Rat.pow_pos (n := 6) xPos; grind)
  apply incompatible_reciprocal_twist_values x c e a b a' b' hx weightPositive weightOrder
  · have h := unitJones_traceAtFour w knot unit
    rw [atFourPower] at h
    change scalarAtFour+weightAtFour*a+b = 5*(c*x^3) at h
    grind
  · have h := unitJones_traceAtFour v knotV twisted
    rw [show v = addPositiveFullTwists d w from rfl, standardBurauTrace_addPositiveFullTwists,
      foldedBurauTrace_addPositiveFullTwists, power_mul, power_mul,
      ← show v = addPositiveFullTwists d w from rfl, twistPower _ (by decide), atFourPower] at h
    change scalarAtFour+weightAtFour*(x^4*a)+x^6*b = 5*((x^6)⁻¹*(c*x^3)) at h
    calc
      _ = x^6*(scalarAtFour+weightAtFour*(x^4*a)+x^6*b) := by grind
      _ = (5*c*x^3)*(x^6*(x^6)⁻¹) := by
        rw [h]
        clear h atFourPower atQuarterPower reciprocalPower twistPower powInv weightPositive weightOrder
        grind
      _ = _ := by rw [x6, Rat.mul_one]
  · rw [show scalarAtFour+weightAtFour*a'+b' = (5/4)*(1/4 : Rat)^(-k) from
      unitJones_traceAtQuarter w knot unit]
    calc
      _ = (5/4)*((1/4 : Rat)^(-k)*c*x^3) := by grind
      _ = _ := by rw [show (1/4 : Rat)^(-k)*c*x^3 = 1 from atQuarterPower, Rat.mul_one]
  · have h := unitJones_traceAtQuarter v knotV twisted
    rw [show v = addPositiveFullTwists d w from rfl, standardBurauTrace_addPositiveFullTwists,
      foldedBurauTrace_addPositiveFullTwists, power_mul, power_mul, powInv, powInv,
      ← show v = addPositiveFullTwists d w from rfl, twistPower _ (by decide +kernel), powInv, Rat.inv_inv] at h
    change scalarAtFour+weightAtFour*((x^4)⁻¹*a')+(x^6)⁻¹*b'=(5/4)*(x^6*(1/4 : Rat)^(-k)) at h
    have cross : x^6*(x^4)⁻¹ = x^2 := by
      calc
        _ = x^2*(x^4*(x^4)⁻¹) := by grind
        _ = x^2 := by rw [x4,Rat.mul_one]
    calc
      _ = x^6*(scalarAtFour+weightAtFour*((x^4)⁻¹*a')+(x^6)⁻¹*b')*c*x^3 := by grind
      _ = (5/4)*x^12*((1/4 : Rat)^(-k)*c*x^3) := by rw [h]; grind
      _ = _ := by rw [show (1/4 : Rat)^(-k)*c*x^3 = 1 from atQuarterPower, Rat.mul_one]
  · have hb := foldedBurauTrace_reciprocal (4 : Rat) (by decide) w
    rw [show (4 : Rat)⁻¹ = 1/4 by decide +kernel] at hb
    change b = (-4 : Rat)^writhe w*b' at hb
    change (-4 : Rat)^writhe w*x^6 = -e at reciprocalPower
    rw [hb]
    grind

private theorem incompatible_unitJones_given_writhe (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (d : Nat) (positive : 0 < d)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (twisted : jonesCoefficient ⟨3,addPositiveFullTwists d w⟩ = oneCoefficient)
    (v offset : Int)
    (hw : writhe w = -((6*d : Nat) : Int)+v)
    (hk : -((writhe w+1)/2) = ((3*d : Nat) : Int)+offset)
    (c e : Rat) (powerFour : (4 : Rat)^offset=c)
    (powerQuarter : (1/4 : Rat)^offset*c=1) (powerNegative : (-4 : Rat)^v = -e)
    (weightPositive : 0 < scalarAtFour*c*(1+e))
    (weightOrder : scalarAtFour*c*(1+e) < 5*c^2+(5/4)*e) : False := by
  let x := (4 : Rat)^d
  have hx : 0 < x := Rat.pow_pos (by decide)
  apply incompatible_unitJones_positiveFullTwists w knot d positive unit twisted
    c e weightPositive weightOrder
  · rw [hk, zpow_add_geometric _ (by decide), powerFour, Rat.mul_comm]
  · rw [hk, zpow_add_geometric _ (by decide +kernel), show (1/4 : Rat) = 4⁻¹ by decide +kernel]
    change ((4⁻¹ : Rat)^d)^3 * (4⁻¹ : Rat)^offset*c*x^3=1
    have cancel : x^3*(x^3)⁻¹ = 1 := Rat.mul_inv_cancel _ (by have := Rat.pow_pos (n := 3) hx; grind)
    have inversePower : ((4⁻¹ : Rat)^d)^3 = (x^3)⁻¹ := by rw [← Field.inv_pow, ← Field.inv_pow]
    rw [show (1/4 : Rat) = 4⁻¹ by decide +kernel] at powerQuarter
    rw [inversePower]
    calc
      _ = (x^3*(x^3)⁻¹)*((4⁻¹ : Rat)^offset*c) := by
        clear powerFour powerQuarter powerNegative weightPositive weightOrder
        grind
      _ = _ := by rw [cancel, powerQuarter, Rat.one_mul]
  · rw [hw, zpow_sub_geometric _ (by decide), powerNegative]
    have same : ((-4 : Rat)^d)^6 = x^6 := by
      rw [← power_mul, Nat.mul_comm, power_mul, show (-4 : Rat)^(6 : Nat) = 4^6 by decide +kernel,
        ← power_mul, Nat.mul_comm, power_mul]
    rw [same]
    have cancel : x^6*(x^6)⁻¹ = 1 := Rat.mul_inv_cancel _ (by have := Rat.pow_pos (n := 6) hx; grind)
    grind

/-- A positive full twist of any four-strand knot word with unit Jones
polynomial has nonunit Jones polynomial. -/
theorem not_unitJones_of_positiveFullTwist
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (d : Nat) (positive : 0 < d) :
    jonesCoefficient ⟨3,addPositiveFullTwists d w⟩ ≠ oneCoefficient := by
  intro twisted
  have sum := writheSum_of_distinct_unitJones_addPositiveFullTwists w knot
    (m := 0) (n := d) (Nat.ne_of_lt positive) unit twisted
  change writhe w+writhe (addPositiveFullTwists d w) = 10 ∨
    writhe w+writhe (addPositiveFullTwists d w) = -10 at sum
  rw [writhe_addPositiveFullTwists] at sum
  rcases sum with upper | lower
  · exact incompatible_unitJones_given_writhe w knot d positive unit twisted 5 (-3)
      (by rw [Int.natCast_mul]; omega) (by rw [Int.natCast_mul]; omega)
      (1/64) 1024 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact incompatible_unitJones_given_writhe w knot d positive unit twisted (-5) 2
      (by rw [Int.natCast_mul]; omega) (by rw [Int.natCast_mul]; omega)
      16 (1/1024) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem addPositiveFullTwists_add (m n : Nat) (w : BraidWord 3) :
    addPositiveFullTwists m (addPositiveFullTwists n w) = addPositiveFullTwists (m+n) w := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [addPositiveFullTwists, ih, Nat.succ_add, addPositiveFullTwists]

/-- At most one index of a positive full-twist family of four-strand
knot words can have unit Jones polynomial. -/
theorem eq_of_unitJones_fullTwistIndices
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) {m n : Nat}
    (unitM : jonesCoefficient ⟨3,addPositiveFullTwists m w⟩ = oneCoefficient)
    (unitN : jonesCoefficient ⟨3,addPositiveFullTwists n w⟩ = oneCoefficient) : m = n := by
  have excluded (i j : Nat) (lt : i < j)
      (unitI : jonesCoefficient ⟨3,addPositiveFullTwists i w⟩ = oneCoefficient)
      (unitJ : jonesCoefficient ⟨3,addPositiveFullTwists j w⟩ = oneCoefficient) : False := by
    have unit : jonesCoefficient ⟨3,addPositiveFullTwists (j-i) (addPositiveFullTwists i w)⟩ =
        oneCoefficient := by
      rwa [addPositiveFullTwists_add, Nat.sub_add_cancel (Nat.le_of_lt lt)]
    exact not_unitJones_of_positiveFullTwist _ ((addPositiveFullTwists_isKnot_iff i w).2 knot)
      unitI (j-i) (by omega) unit
  rcases Nat.lt_trichotomy m n with lt | eq | gt
  · exact False.elim (excluded m n lt unitM unitN)
  · exact eq
  · exact False.elim (excluded n m gt unitN unitM)

end Jones.TL₄
