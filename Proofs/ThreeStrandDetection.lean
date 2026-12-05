import Statement

/-!
# Detecting the unknot among three-strand braids

This file checks the degree argument from Stoimenow's three-braid theorem
and the resulting two-band reductions. The topological inputs are stated
as hypotheses of the final theorem.
-/

namespace Jones.ThreeStrand

/-- The three band generators with cyclic relation `b a = a c = c b`. -/
inductive Band where
  | a
  | b
  | c
  deriving DecidableEq

private def a (s : Sign) : Crossing 2 := ⟨0, s⟩
private def b (s : Sign) : Crossing 2 := ⟨1, s⟩

/-- The diagonal band is `a⁻¹ b a`, equivalently `b a b⁻¹`. -/
def bandWord (i : Band) (s : Sign) : BraidWord 2 :=
  match i with
  | .a => [a s]
  | .b => [b s]
  | .c => [a .negative, b s, a .positive]

private def equiv (x y : BraidWord 2) : Prop := MarkovEquivalent ⟨2, x⟩ ⟨2, y⟩

local infix:50 " ≈₃ " => equiv

private theorem equiv_trans {x y z : BraidWord 2} (h : x ≈₃ y) (k : y ≈₃ z) : x ≈₃ z :=
  MarkovEquivalent.trans h k

local instance : Trans equiv equiv equiv := ⟨equiv_trans⟩

private theorem equiv_symm {x y : BraidWord 2} (h : x ≈₃ y) : y ≈₃ x :=
  MarkovEquivalent.symm h

private theorem cycle (front back : BraidWord 2) : front ++ back ≈₃ back ++ front :=
  .step (.cycle front back)

private theorem cancel (front back : BraidWord 2) (i : Fin 2) (s : Sign) :
    front ++ [⟨i, s⟩, ⟨i, s.flip⟩] ++ back ≈₃ front ++ back := by
  have move := BraidStep.context front back (BraidStep.cancel i s)
  exact .step (.artin (by simpa using move))

private theorem braidRelation (front back : BraidWord 2) :
    front ++ [a .positive, b .positive, a .positive] ++ back ≈₃
      front ++ [b .positive, a .positive, b .positive] ++ back :=
  .step (.artin (.context front back (.braid 0 1 (by decide))))

private theorem negativeRelation (front back : BraidWord 2) :
    front ++ [b .negative, a .negative, b .negative] ++ back ≈₃
      front ++ [a .negative, b .negative, a .negative] ++ back := by
  let left : BraidWord 2 := front ++ [b .negative, a .negative, b .negative]
  let right : BraidWord 2 := [a .negative, b .negative, a .negative] ++ back
  have insert : left ++ [a .positive, b .positive, a .positive] ++ right ≈₃ left ++ back := by
    calc
      _ ≈₃ left ++ [a .positive, b .positive, b .negative, a .negative] ++ back := by
        simpa [left, right, a, b, Sign.flip, List.append_assoc] using
          cancel (left ++ [a .positive, b .positive]) ([b .negative, a .negative] ++ back) 0 .positive
      _ ≈₃ left ++ [a .positive, a .negative] ++ back := by
        simpa [a, b, Sign.flip, List.append_assoc] using
          cancel (left ++ [a .positive]) ([a .negative] ++ back) 1 .positive
      _ ≈₃ _ := cancel left back 0 .positive
  have erase : left ++ [b .positive, a .positive, b .positive] ++ right ≈₃ front ++ right := by
    calc
      _ ≈₃ front ++ [b .negative, a .negative, a .positive, b .positive] ++ right := by
        simpa [left, a, b, Sign.flip, List.append_assoc] using
          cancel (front ++ [b .negative, a .negative]) ([a .positive, b .positive] ++ right) 1 .negative
      _ ≈₃ front ++ [b .negative, b .positive] ++ right := by
        simpa [a, b, Sign.flip, List.append_assoc] using
          cancel (front ++ [b .negative]) ([b .positive] ++ right) 0 .negative
      _ ≈₃ _ := cancel front right 1 .negative
  simpa only [left, right, List.append_assoc] using
    equiv_trans (equiv_symm insert) (equiv_trans (braidRelation left right) erase)

private theorem diagonalAlternative (front back : BraidWord 2) (s : Sign) :
    front ++ bandWord .c s ++ back ≈₃ front ++ [b .positive, a s, b .negative] ++ back := by
  cases s
  · calc
      _ ≈₃ (front ++ [a .negative]) ++ [b .positive, a .positive, b .positive] ++
          ([b .negative] ++ back) := equiv_symm (by
            simpa [bandWord, a, b, Sign.flip, List.append_assoc] using
              cancel (front ++ [a .negative, b .positive, a .positive]) back 1 .positive)
      _ ≈₃ (front ++ [a .negative]) ++ [a .positive, b .positive, a .positive] ++
          ([b .negative] ++ back) := equiv_symm (braidRelation _ _)
      _ ≈₃ _ := by
        simpa [a, b, Sign.flip, List.append_assoc] using
          cancel front ([b .positive, a .positive, b .negative] ++ back) 0 .negative
  · calc
      _ ≈₃ (front ++ [b .positive]) ++ [b .negative, a .negative, b .negative] ++
          ([a .positive] ++ back) := equiv_symm (by
            simpa [bandWord, a, b, Sign.flip, List.append_assoc] using
              cancel front ([a .negative, b .negative, a .positive] ++ back) 1 .positive)
      _ ≈₃ (front ++ [b .positive]) ++ [a .negative, b .negative, a .negative] ++
          ([a .positive] ++ back) := negativeRelation _ _
      _ ≈₃ _ := by
        simpa [a, b, Sign.flip, List.append_assoc] using
          cancel (front ++ [b .positive, a .negative, b .negative]) back 0 .negative

private theorem conjugatedPair (i j : Fin 2) (s t u : Sign) :
    [⟨i, s⟩, ⟨i, u.flip⟩, ⟨j, t⟩, ⟨i, u⟩] ≈₃ [⟨i, s⟩, ⟨j, t⟩] := by
  apply equiv_trans (cycle [⟨i, s⟩, ⟨i, u.flip⟩, ⟨j, t⟩] [⟨i, u⟩])
  cases s <;> cases u
  · exact cancel [⟨i, .positive⟩] [⟨j, t⟩] i .positive
  · exact cancel [] [⟨i, .positive⟩, ⟨j, t⟩] i .negative
  · exact cancel [] [⟨i, .negative⟩, ⟨j, t⟩] i .positive
  · exact cancel [⟨i, .negative⟩] [⟨j, t⟩] i .negative

private theorem adjacentPair_isUnknot (s t : Sign) : IsUnknot ⟨2, [a s, b t]⟩ := by
  let w : BraidWord 1 := [⟨0, s⟩]
  have first : MarkovEquivalent unknot ⟨1, w⟩ := .step (.stabilize [] s)
  have second : MarkovEquivalent ⟨1, w⟩ ⟨2, [a s, b t]⟩ := .step (.stabilize w t)
  exact .symm (.trans first second)

private theorem ab (s t : Sign) : IsUnknot ⟨2, bandWord .a s ++ bandWord .b t⟩ :=
  adjacentPair_isUnknot s t

private theorem ac (s t : Sign) : IsUnknot ⟨2, bandWord .a s ++ bandWord .c t⟩ :=
  .trans (conjugatedPair 0 1 s t .positive) (adjacentPair_isUnknot s t)

private theorem bc (s t : Sign) : IsUnknot ⟨2, bandWord .b s ++ bandWord .c t⟩ := by
  exact .trans (diagonalAlternative [b s] [] t)
    (.trans (conjugatedPair 1 0 s t .negative)
      (.trans (cycle [b s] [a t]) (adjacentPair_isUnknot t s)))

private theorem swapPair {i j : Band} {s t : Sign}
    (h : IsUnknot ⟨2, bandWord i s ++ bandWord j t⟩) :
    IsUnknot ⟨2, bandWord j t ++ bandWord i s⟩ :=
  .trans (cycle (bandWord j t) (bandWord i s)) h

/-- Each band induces one of the three transpositions. The two-band closure
has one component precisely when the two band generators are distinct. -/
theorem twoBand_componentCount (i j : Band) (s t : Sign) :
    componentCount ((bandWord i s ++ bandWord j t).map fun c => (c.index, .crossed)) =
      if i = j then 3 else 1 := by
  cases i <;> cases j <;> cases s <;> cases t <;> decide

/-- Every two-band knot on three strands destabilizes to the unknot. -/
theorem twoBand_isUnknot (i j : Band) (s t : Sign)
    (knot : IsKnot ⟨2, bandWord i s ++ bandWord j t⟩) :
    IsUnknot ⟨2, bandWord i s ++ bandWord j t⟩ := by
  have different : i ≠ j := by
    intro h
    subst j
    change componentCount ((bandWord i s ++ bandWord i t).map fun c => (c.index, .crossed)) = 1 at knot
    have hc := twoBand_componentCount i i s t
    rw [knot] at hc
    simp at hc
  cases i <;> cases j
  · exact False.elim (different rfl)
  · exact ab s t
  · exact ac s t
  · exact swapPair (ab t s)
  · exact False.elim (different rfl)
  · exact bc s t
  · exact swapPair (ac t s)
  · exact swapPair (bc t s)
  · exact False.elim (different rfl)

private def mirrorCrossing {n : Nat} (c : Crossing n) : Crossing n := ⟨c.index, c.sign.flip⟩

private theorem flip_exponent (s : Sign) : s.flip.exponent = -s.exponent := by
  cases s <;> decide

private theorem bracketStates_mirror {n : Nat} (w : BraidWord n) :
    bracketStates (w.map mirrorCrossing) =
      (bracketStates w).map (fun (rows, e) => (rows, -e)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.map_cons, bracketStates, ih, bracketStates, List.flatMap_map, List.map_flatMap]
    simp [mirrorCrossing, flip_exponent, Int.neg_add, Int.sub_eq_add_neg]

private theorem loopPowerCoefficient_neg (n : Nat) (e : Int) :
    loopPowerCoefficient n (-e) = loopPowerCoefficient n e := by
  induction n generalizing e with
  | zero => simp [loopPowerCoefficient, oneCoefficient]
  | succ n ih =>
    rw [loopPowerCoefficient, loopPowerCoefficient,
      show -e - 2 = -(e + 2) by omega, show -e + 2 = -(e - 2) by omega,
      ih, ih]
    omega

private theorem writhe_mirror {n : Nat} (w : BraidWord n) :
    ((w.map mirrorCrossing).map fun c => c.sign.exponent).sum =
      -((w.map fun c => c.sign.exponent).sum) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [List.map_cons, List.sum_cons, mirrorCrossing, flip_exponent, ih, Int.neg_add]

/-- Mirroring a braid negates the Laurent exponents in the challenge. -/
theorem jonesCoefficient_mirror {n : Nat} (w : BraidWord n) (e : Int) :
    jonesCoefficient ⟨n, w.map (fun c => ⟨c.index, c.sign.flip⟩)⟩ e =
      jonesCoefficient ⟨n, w⟩ (-e) := by
  let writhe := (w.map fun c => c.sign.exponent).sum
  change jonesCoefficient ⟨n, w.map mirrorCrossing⟩ e = _
  simp only [jonesCoefficient, bracketStates_mirror, List.map_map, Function.comp_def]
  have hw := writhe_mirror w
  simp only [List.map_map, Function.comp_def] at hw
  have parity : (-((w.map fun c => c.sign.exponent).sum)) % 2 = 0 ↔
      ((w.map fun c => c.sign.exponent).sum) % 2 = 0 := by omega
  have exponents (d : Int) : e + 3 * -writhe - -d = -(-e + 3 * writhe - d) := by omega
  dsimp only [writhe] at exponents
  simp only [hw, parity, exponents, loopPowerCoefficient_neg]

/-- In Stoimenow's degree estimates, take `lo` and `hi` to be twice the
extremal degrees in `t`. Under `t = A⁻⁴` their coefficients occur at
`-2 * lo` and `-2 * hi` in the challenge. -/
structure JonesExtremes (w : BraidWord 2) (lo hi : Int) : Prop where
  lowest : jonesCoefficient ⟨2, w⟩ (-2 * lo) ≠ 0
  highest : jonesCoefficient ⟨2, w⟩ (-2 * hi) ≠ 0
  outside : ∀ e : Int, e < -2 * hi ∨ -2 * lo < e → jonesCoefficient ⟨2, w⟩ e = 0

/-- The mutually exhaustive degree conclusions used from Stoimenow's
Theorem 3.5, with the negative boundary case included by mirroring. -/
def DegreeCases (chi lo hi : Int) : Prop :=
  lo = 1 - chi ∨ hi = chi - 1 ∨ hi - lo = 2 * (3 - chi) ∨
    hi = 5 - 3 * chi ∨ lo = 3 * chi - 5

theorem chi_eq_one_of_degree_cases (w : BraidWord 2) (chi lo hi : Int)
    (chiBound : chi ≤ 1) (extremes : JonesExtremes w lo hi)
    (cases : DegreeCases chi lo hi) (unit : jonesCoefficient ⟨2, w⟩ = oneCoefficient) :
    chi = 1 := by
  have eZero (e : Int) (h : jonesCoefficient ⟨2, w⟩ e ≠ 0) : e = 0 := by
    by_cases he : e = 0
    · exact he
    · simp [unit, oneCoefficient, he] at h
  have hLo := eZero _ extremes.lowest
  have hHi := eZero _ extremes.highest
  rcases cases with h | h | h | h | h <;> omega

/-- A minimal band representative of Euler characteristic `chi`. The
topological existence theorem is an explicit input to the reduction. -/
def HasMinimalBandWord (w : BraidWord 2) (chi : Int) : Prop :=
  ∃ bands : List (Band × Sign),
    (bands.length : Int) = 3 - chi ∧
    IsKnot ⟨2, bands.flatMap (fun (i, s) => bandWord i s)⟩ ∧
    MarkovEquivalent ⟨2, w⟩ ⟨2, bands.flatMap (fun (i, s) => bandWord i s)⟩

/-- Conditional three-strand detection using exactly the degree and minimal
band word inputs from the published three-braid results. -/
theorem detects_of_degree_cases_and_minimal_band_word (w : BraidWord 2) (chi lo hi : Int)
    (chiBound : chi ≤ 1) (extremes : JonesExtremes w lo hi)
    (cases : DegreeCases chi lo hi) (normalForm : HasMinimalBandWord w chi)
    (unit : jonesCoefficient ⟨2, w⟩ = oneCoefficient) : IsUnknot ⟨2, w⟩ := by
  obtain ⟨bands, hLen, knot, markov⟩ := normalForm
  have hChi := chi_eq_one_of_degree_cases w chi lo hi chiBound extremes cases unit
  have two : bands.length = 2 := by omega
  match bands with
  | [(i, s), (j, t)] =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at knot markov
    exact .trans markov (twoBand_isUnknot i j s t knot)
  | [] | [_] | _ :: _ :: _ :: _ => simp at two

end Jones.ThreeStrand
