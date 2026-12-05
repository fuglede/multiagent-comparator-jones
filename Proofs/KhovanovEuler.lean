import Statement

/-!
# Reduced Khovanov chain Euler characteristic of a braid closure

Use the closure arc at column zero as the marked arc. In each resolution its circle
has the fixed label `X` of degree `-1`. The reduction shifts that label to
degree zero, leaving one free label of degree `±1` for every other circle.
-/

namespace Jones.Khovanov

abbrev ResolvedRows (n : Nat) := List (Fin n × Routing)

/-- The zero resolution has bracket weight `A`, and the one resolution has
weight `A⁻¹`, independent of the crossing sign. -/
def cubeStates : BraidWord n → List (ResolvedRows n × Nat)
  | [] => [([], 0)]
  | c :: word =>
    (cubeStates word).flatMap fun (rows, height) =>
      match c.sign with
      | .positive =>
        [((c.index, .vertical) :: rows, height), ((c.index, .capCup) :: rows, height + 1)]
      | .negative =>
        [((c.index, .capCup) :: rows, height), ((c.index, .vertical) :: rows, height + 1)]

def negativeCrossings (word : BraidWord n) : Nat :=
  (word.filter fun c => c.sign == .negative).length

def writhe (word : BraidWord n) : Int :=
  (word.map fun c => c.sign.exponent).sum

/-- The normalized cohomological degree is the cube height minus the number of
negative crossings. -/
def homologicalDegree (word : BraidWord n) (height : Nat) : Int :=
  (height : Int) - negativeCrossings word

/-- Add this shift to the sum of the free labels' quantum degrees. -/
def quantumShift (word : BraidWord n) (height : Nat) : Int :=
  homologicalDegree word height + writhe word

/-- The coefficient of `q^j` in `(q + q⁻¹)^m`. Each free circle has one
label of each quantum degree, so this counts the degree-`j` labelings. -/
def labelCoefficient : Nat → Int → Int
  | 0, j => oneCoefficient j
  | m + 1, j => labelCoefficient m (j - 1) + labelCoefficient m (j + 1)

/-- The sign `(-1)^i`, defined for negative degrees as well. -/
def paritySign (i : Int) : Int := if i % 2 = 0 then 1 else -1

/-- The Euler coefficient of the reduced cube chain groups, with integer
coefficients recording the signed dimensions over any coefficient field. -/
def reducedChainEulerCoefficient (b : Braid) (j : Int) : Int :=
  ((cubeStates b.word).map fun (rows, height) =>
    paritySign (homologicalDegree b.word height) *
      labelCoefficient (componentCount rows - 1) (j - quantumShift b.word height)).sum

private theorem paritySign_add (a b : Int) :
    paritySign (a + b) = paritySign a * paritySign b := by
  unfold paritySign
  split <;> split <;> split <;> first | rfl | omega

private theorem paritySign_add_one (a : Int) : paritySign (a + 1) = -paritySign a := by
  rw [paritySign_add]
  simp [paritySign]

private theorem paritySign_sub_one (a : Int) : paritySign (a - 1) = -paritySign a := by
  change paritySign (a + (-1)) = _
  rw [paritySign_add]
  simp [paritySign]

private theorem loopPowerCoefficient_even (m : Nat) (d : Int) :
    loopPowerCoefficient m (-2 * d) = paritySign d * labelCoefficient m d := by
  induction m generalizing d with
  | zero =>
    by_cases h : d = 0
    · simp [h, loopPowerCoefficient, labelCoefficient, oneCoefficient, paritySign]
    · have h' : -2 * d ≠ 0 := by omega
      simp [loopPowerCoefficient, labelCoefficient, oneCoefficient, h, h']
  | succ m ih =>
    rw [loopPowerCoefficient, labelCoefficient]
    rw [show -2 * d - 2 = -2 * (d + 1) by omega,
      show -2 * d + 2 = -2 * (d - 1) by omega, ih, ih,
      paritySign_add_one, paritySign_sub_one]
    rw [Int.mul_add]
    simp only [Int.neg_mul, Int.neg_neg, Int.sub_neg, Int.add_comm]

private theorem loopPowerCoefficient_odd (m : Nat) (e : Int) (h : e % 2 ≠ 0) :
    loopPowerCoefficient m e = 0 := by
  induction m generalizing e with
  | zero =>
    have he : e ≠ 0 := by omega
    simp [loopPowerCoefficient, oneCoefficient, he]
  | succ m ih =>
    rw [loopPowerCoefficient, ih (e - 2) (by omega), ih (e + 2) (by omega)]
    rfl

/-- The crossing count is the writhe plus twice the number of negative crossings. -/
theorem length_eq_writhe_add (word : BraidWord n) :
    (word.length : Int) = writhe word + 2 * negativeCrossings word := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    cases c with
    | mk index sign =>
      cases sign <;>
        simp [writhe, negativeCrossings, Sign.exponent] at ih ⊢ <;> omega

private theorem sum_map_flatMap (xs : List α) (f : α → List β) (g : β → Int) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, List.sum_append]

/-- At height `r`, the bracket exponent is `length - 2*r`. At a negative
crossing the two generating lists order the local choices oppositely. -/
private theorem bracket_sum_eq_cube_sum (word : BraidWord n)
    (f : ResolvedRows n → Int → Int) :
    ((bracketStates word).map fun (rows, exponent) => f rows exponent).sum =
      ((cubeStates word).map fun (rows, height) =>
        f rows ((word.length : Int) - 2 * height)).sum := by
  induction word generalizing f with
  | nil => simp [bracketStates, cubeStates]
  | cons c word ih =>
    rw [bracketStates, cubeStates, sum_map_flatMap, sum_map_flatMap]
    let contribution (rows : ResolvedRows n) (exponent : Int) :=
      f ((c.index, .vertical) :: rows) (exponent + c.sign.exponent) +
        f ((c.index, .capCup) :: rows) (exponent - c.sign.exponent)
    calc
      _ = ((bracketStates word).map fun (rows, exponent) => contribution rows exponent).sum := by
        congr 1
        apply List.map_congr_left
        rintro ⟨rows, exponent⟩ _
        simp [contribution]
      _ = _ := ?_
    rw [ih contribution]
    congr 1
    apply List.map_congr_left
    intro state _
    rcases state with ⟨rows, height⟩
    have h₀ : ((c :: word).length : Int) - 2 * height =
        (word.length : Int) - 2 * height + 1 := by simp; omega
    have h₁ : ((c :: word).length : Int) - 2 * ((height + 1 : Nat) : Int) =
        (word.length : Int) - 2 * height - 1 := by simp; omega
    cases c with
    | mk index sign =>
      cases sign <;>
        simp only [contribution, Sign.exponent, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Int.add_zero, h₀, h₁, Int.sub_neg] <;>
        simp [Int.sub_eq_add_neg, Int.add_comm]

private theorem mul_sum_map (k : Int) (xs : List α) (f : α → Int) :
    k * (xs.map f).sum = (xs.map fun x => k * f x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Int.mul_add, ih]

/-- After the variable substitution `q = -A⁻²`, the coefficient at
`A^(-2*j)` is the signed reduced chain Euler coefficient at `q^j`. -/
theorem jonesCoefficient_at_quantumDegree (b : Braid) (j : Int) :
    jonesCoefficient b (-2 * j) = paritySign j * reducedChainEulerCoefficient b j := by
  change paritySign (writhe b.word) *
    ((bracketStates b.word).map fun (rows, exponent) =>
      loopPowerCoefficient (componentCount rows - 1) (-2 * j + 3 * writhe b.word - exponent)).sum = _
  rw [bracket_sum_eq_cube_sum b.word (fun rows exponent =>
    loopPowerCoefficient (componentCount rows - 1) (-2 * j + 3 * writhe b.word - exponent))]
  unfold reducedChainEulerCoefficient
  rw [mul_sum_map, mul_sum_map]
  congr 1
  apply List.map_congr_left
  intro state _
  rcases state with ⟨rows, height⟩
  have he : -2 * j + 3 * writhe b.word - ((b.word.length : Int) - 2 * height) =
      -2 * (j - quantumShift b.word height) := by
    unfold quantumShift homologicalDegree
    have := length_eq_writhe_add b.word
    omega
  simp only [he, loopPowerCoefficient_even, ← Int.mul_assoc]
  have hsign : paritySign (writhe b.word) * paritySign (j - quantumShift b.word height) =
      paritySign j * paritySign (homologicalDegree b.word height) := by
    rw [← paritySign_add, ← paritySign_add]
    unfold quantumShift paritySign
    have hmod : (writhe b.word + (j - (homologicalDegree b.word height + writhe b.word))) % 2 =
        (j + homologicalDegree b.word height) % 2 := by omega
    rw [hmod]
  rw [hsign]

/-- The substitution uses only even powers of `A`, also for links. -/
theorem jonesCoefficient_eq_zero_of_odd (b : Braid) (e : Int) (h : e % 2 ≠ 0) :
    jonesCoefficient b e = 0 := by
  change paritySign (writhe b.word) *
    ((bracketStates b.word).map fun (rows, exponent) =>
      loopPowerCoefficient (componentCount rows - 1) (e + 3 * writhe b.word - exponent)).sum = 0
  rw [bracket_sum_eq_cube_sum b.word (fun rows exponent =>
    loopPowerCoefficient (componentCount rows - 1) (e + 3 * writhe b.word - exponent))]
  have hs : ∀ (states : List (ResolvedRows b.gaps × Nat)),
      (states.map fun (rows, height) =>
        loopPowerCoefficient (componentCount rows - 1)
          (e + 3 * writhe b.word - ((b.word.length : Int) - 2 * height))).sum = 0 := by
    intro states
    induction states with
    | nil => rfl
    | cons state states ih =>
      rcases state with ⟨rows, height⟩
      simp only [List.map_cons, List.sum_cons, ih, Int.add_zero]
      apply loopPowerCoefficient_odd
      have := length_eq_writhe_add b.word
      omega
  rw [hs, Int.mul_zero]

/-- The unit Jones condition expressed entirely in quantum degrees. -/
theorem jonesCoefficient_eq_one_iff (b : Braid) :
    jonesCoefficient b = oneCoefficient ↔ reducedChainEulerCoefficient b = oneCoefficient := by
  have hunit (j : Int) : oneCoefficient (-2 * j) = paritySign j * oneCoefficient j := by
    simpa [loopPowerCoefficient, labelCoefficient] using loopPowerCoefficient_even 0 j
  constructor
  · intro h
    funext j
    have hj := jonesCoefficient_at_quantumDegree b j
    rw [h, hunit] at hj
    unfold paritySign at hj
    split at hj <;> omega
  · intro h
    funext e
    by_cases he : e % 2 = 0
    · have hje : e = -2 * (-(e / 2)) := by omega
      rw [hje, jonesCoefficient_at_quantumDegree, h, hunit]
    · have hne : e ≠ 0 := by omega
      rw [jonesCoefficient_eq_zero_of_odd b e he]
      simp [oneCoefficient, hne]

private def trefoil (sign : Sign) : Braid :=
  ⟨1, List.replicate 3 ⟨0, sign⟩⟩

example (j : Int) : reducedChainEulerCoefficient unknot j = oneCoefficient j := by
  change 1 * oneCoefficient (j - 0) + 0 = oneCoefficient j
  simp

example : IsKnot (trefoil .positive) ∧ IsKnot (trefoil .negative) := by
  unfold IsKnot
  decide

example (j : Int) :
    reducedChainEulerCoefficient (trefoil .positive) j =
      oneCoefficient (j - 2) + oneCoefficient (j - 6) - oneCoefficient (j - 8) := by
  change ([
    1 * labelCoefficient 1 (j - 3),
    -1 * labelCoefficient 0 (j - 4),
    -1 * labelCoefficient 0 (j - 4),
    1 * labelCoefficient 1 (j - 5),
    -1 * labelCoefficient 0 (j - 4),
    1 * labelCoefficient 1 (j - 5),
    1 * labelCoefficient 1 (j - 5),
    -1 * labelCoefficient 2 (j - 6)] : List Int).sum = _
  simp [labelCoefficient, Int.sub_eq_add_neg, Int.add_assoc]
  omega

example (j : Int) :
    reducedChainEulerCoefficient (trefoil .negative) j =
      oneCoefficient (j + 2) + oneCoefficient (j + 6) - oneCoefficient (j + 8) := by
  change ([
    -1 * labelCoefficient 2 (j - (-6)),
    1 * labelCoefficient 1 (j - (-5)),
    1 * labelCoefficient 1 (j - (-5)),
    -1 * labelCoefficient 0 (j - (-4)),
    1 * labelCoefficient 1 (j - (-5)),
    -1 * labelCoefficient 0 (j - (-4)),
    -1 * labelCoefficient 0 (j - (-4)),
    1 * labelCoefficient 1 (j - (-3))] : List Int).sum = _
  simp [labelCoefficient, Int.sub_eq_add_neg, Int.add_assoc]
  omega

end Jones.Khovanov
