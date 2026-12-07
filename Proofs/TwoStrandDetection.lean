import Proofs.TwoStrandLoops
import Proofs.SignedArtinMoves

/-!
# Jones detection on at most two strands

A two-strand smoothing state is determined by the choices of cap and cup. The
ordinary trace closes the two strands. Closing with one extra cap and cup gives
a second trace whose coefficient evolves by a monomial at each crossing.
-/

namespace Jones.TwoStrand

private def letter (s : Sign) : Crossing 1 := ⟨0, s⟩

private def states : BraidWord 1 → List (List Bool × Int)
  | [] => [([], 0)]
  | c :: w => (states w).flatMap fun (choices, a) =>
      [(false :: choices, a + c.sign.exponent), (true :: choices, a - c.sign.exponent)]

private theorem states_spec (w : BraidWord 1) :
    bracketStates w = (states w).map (fun (choices, a) => (smoothingRows choices, a)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have h : c.index = 0 := Subsingleton.elim _ _
    simp [bracketStates, states, ih, List.flatMap_map, List.map_flatMap, smoothingRows, h]

private def stateSum (weight : Nat → Int → Int) (w : BraidWord 1) (e : Int) : Int :=
  ((states w).map fun (choices, a) => weight (cupCount choices) (e - a)).sum

private theorem stateSum_cons (weight : Nat → Int → Int) (c : Crossing 1)
    (w : BraidWord 1) (e : Int) :
    stateSum weight (c :: w) e =
      stateSum weight w (e - c.sign.exponent) +
        stateSum (fun k => weight (k+1)) w (e + c.sign.exponent) := by
  simp only [stateSum, states, List.map_flatMap]
  induction states w with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨choices, a⟩ := p
    have hv : e - (a + c.sign.exponent) = e - c.sign.exponent - a := by omega
    have hc : e - (a - c.sign.exponent) = e + c.sign.exponent - a := by omega
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.sum_cons, cupCount_false, cupCount_true, hv, hc]
    simp only [List.map_cons, List.map_nil, cupCount_false, cupCount_true] at ih
    rw [ih]
    omega

private def bracketWeight (k : Nat) : Int → Int :=
  loopPowerCoefficient ((if k = 0 then 2 else k) - 1)

private def bracket (w : BraidWord 1) : Int → Int :=
  stateSum bracketWeight w

private def cappedBracket (w : BraidWord 1) : Int → Int :=
  stateSum loopPowerCoefficient w

private theorem bracket_cons (c : Crossing 1) (w : BraidWord 1) (e : Int) :
    bracket (c :: w) e =
      bracket w (e - c.sign.exponent) + cappedBracket w (e + c.sign.exponent) := by
  simp [bracket, cappedBracket, stateSum_cons, bracketWeight]

private theorem sum_map_neg_sub {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => -f x - g x)).sum = -(xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem cappedBracket_cons (c : Crossing 1) (w : BraidWord 1) (e : Int) :
    cappedBracket (c :: w) e = -cappedBracket w (e + 3 * c.sign.exponent) := by
  rw [cappedBracket, stateSum_cons]
  have h (x : Int) :
      stateSum (fun k => loopPowerCoefficient (k+1)) w x =
        -cappedBracket w (x-2) - cappedBracket w (x+2) := by
    simp only [cappedBracket, stateSum, loopPowerCoefficient]
    have h₁ (a : Int) : x - a - 2 = x - 2 - a := by omega
    have h₂ (a : Int) : x - a + 2 = x + 2 - a := by omega
    simp only [h₁, h₂]
    exact sum_map_neg_sub (states w) _ _
  rw [h]
  cases c.sign <;> simp only [Sign.exponent]
  · have h₁ : e + 1 - 2 = e - 1 := by omega
    have h₂ : e + 1 + 2 = e + 3 * 1 := by omega
    rw [h₁, h₂]
    change cappedBracket w (e-1) + (-cappedBracket w (e-1) -
      cappedBracket w (e + 3 * 1)) = _
    omega
  · have h₁ : e + -1 + 2 = e - -1 := by omega
    have h₂ : e + -1 - 2 = e + 3 * -1 := by omega
    rw [h₁, h₂]
    change cappedBracket w (e - -1) + (-cappedBracket w (e + 3 * -1) -
      cappedBracket w (e - -1)) = _
    omega

private def writhe (w : BraidWord 1) : Int :=
  (w.map fun c => c.sign.exponent).sum

private theorem writhe_cons (c : Crossing 1) (w : BraidWord 1) :
    writhe (c :: w) = c.sign.exponent + writhe w := rfl

private def paritySign (x : Int) : Int := if x % 2 = 0 then 1 else -1

private theorem paritySign_add (s : Sign) (x : Int) :
    paritySign (s.exponent + x) = -paritySign x := by
  have hs : s.exponent = 1 ∨ s.exponent = -1 := by cases s <;> simp [Sign.exponent]
  by_cases h : x % 2 = 0
  · have h' : (s.exponent + x) % 2 ≠ 0 := by omega
    simp [paritySign, h, h']
  · have h' : (s.exponent + x) % 2 = 0 := by omega
    simp [paritySign, h, h']

private theorem cappedBracket_eval (w : BraidWord 1) (e : Int) :
    cappedBracket w e = paritySign (writhe w) * oneCoefficient (e + 3 * writhe w) := by
  induction w generalizing e with
  | nil => simp [cappedBracket, stateSum, states, writhe, paritySign, loopPowerCoefficient]
  | cons c w ih =>
    rw [cappedBracket_cons, ih, writhe_cons, paritySign_add]
    rw [Int.neg_mul]
    rw [show e + 3 * c.sign.exponent + 3 * writhe w =
      e + 3 * (c.sign.exponent + writhe w) by omega]

private def coefficient (w : BraidWord 1) (e : Int) : Int :=
  paritySign (writhe w) * bracket w (e + 3 * writhe w)

private theorem jones_eq (w : BraidWord 1) (e : Int) :
    jonesCoefficient ⟨1, w⟩ e = coefficient w e := by
  simp [jonesCoefficient, states_spec, List.map_map, Function.comp_def, coefficient, paritySign, writhe, bracket,
    stateSum, bracketWeight, smoothing_componentCount]
  rfl

private theorem coefficient_cons (c : Crossing 1) (w : BraidWord 1) (e : Int) :
    coefficient (c :: w) e =
      -coefficient w (e + 2 * c.sign.exponent) -
        oneCoefficient (e + 6 * writhe w + 4 * c.sign.exponent) := by
  simp only [coefficient, writhe_cons, paritySign_add, bracket_cons, cappedBracket_eval]
  have h₁ : e + 3 * (c.sign.exponent + writhe w) - c.sign.exponent =
      e + 2 * c.sign.exponent + 3 * writhe w := by omega
  have h₂ : e + 3 * (c.sign.exponent + writhe w) + c.sign.exponent + 3 * writhe w =
      e + 6 * writhe w + 4 * c.sign.exponent := by omega
  rw [h₁, h₂]
  by_cases h : writhe w % 2 = 0 <;> simp [paritySign, h, Int.sub_eq_add_neg, Int.neg_add]

private theorem oneCoefficient_neg (e : Int) : oneCoefficient (-e) = oneCoefficient e := by
  simp [oneCoefficient]

private theorem coefficient_nil (e : Int) :
    coefficient [] e = -oneCoefficient (e-2) - oneCoefficient (e+2) := by
  simp [coefficient, paritySign, writhe, bracket, stateSum, states, bracketWeight, loopPowerCoefficient]

private def power (s : Sign) (n : Nat) : BraidWord 1 := List.replicate n (letter s)

private theorem power_succ (s : Sign) (n : Nat) : power s (n+1) = letter s :: power s n :=
  List.replicate_succ

private theorem writhe_power (s : Sign) (n : Nat) : writhe (power s n) = n * s.exponent := by
  induction n with
  | zero => simp [writhe, power]
  | succ n ih =>
    rw [power_succ, writhe_cons, ih]
    change s.exponent + (↑n : Int) * s.exponent = (↑n + 1) * s.exponent
    rw [Int.add_mul, Int.one_mul]
    exact Int.add_comm _ _

private theorem coefficient_unit_positive (e : Int) : coefficient (power .positive 1) e = oneCoefficient e := by
  rw [power_succ, coefficient_cons]
  change -coefficient [] (e + 2 * 1) - oneCoefficient (e + 6 * 0 + 4 * 1) = _
  rw [coefficient_nil]
  have h₁ : e + 2 * 1 - 2 = e := by omega
  have h₂ : e + 2 * 1 + 2 = e + 6 * 0 + 4 * 1 := by omega
  rw [h₁, h₂]
  omega

private theorem coefficient_mirror_power (n : Nat) (e : Int) :
    coefficient (power .negative n) e = coefficient (power .positive n) (-e) := by
  induction n generalizing e with
  | zero =>
    change coefficient [] e = coefficient [] (-e)
    simp only [coefficient_nil]
    have h₁ : -e - 2 = -(e + 2) := by omega
    have h₂ : -e + 2 = -(e - 2) := by omega
    rw [h₁, h₂, oneCoefficient_neg, oneCoefficient_neg]
    omega
  | succ n ih =>
    simp only [power_succ, coefficient_cons, writhe_power, letter, Sign.exponent, ih]
    have h₁ : -(e + 2 * -1) = -e + 2 * 1 := by omega
    have h₂ : -e + 6 * (↑n * 1) + 4 * 1 = -(e + 6 * (↑n * -1) + 4 * -1) := by omega
    rw [h₁, h₂, oneCoefficient_neg]

private theorem positive_below (n : Nat) (e : Int) (h : e < 2 - 6 * (↑(n+1) : Int)) :
    coefficient (power .positive (n+1)) e = 0 := by
  induction n generalizing e with
  | zero =>
    rw [coefficient_unit_positive]
    simp [oneCoefficient, show e ≠ 0 by omega]
  | succ n ih =>
    rw [power_succ, coefficient_cons, writhe_power]
    change -coefficient (power .positive (n+1)) (e + 2 * 1) -
      oneCoefficient (e + 6 * ((↑(n+1) : Int) * 1) + 4 * 1) = 0
    rw [ih _ (by omega)]
    simp [oneCoefficient]
    omega

private theorem positive_above (n : Nat) (e : Int) (h : 0 < e) :
    coefficient (power .positive (n+1)) e = 0 := by
  induction n generalizing e with
  | zero =>
    rw [coefficient_unit_positive]
    simp [oneCoefficient, show e ≠ 0 by omega]
  | succ n ih =>
    rw [power_succ,coefficient_cons,writhe_power]
    change -coefficient (power .positive (n+1)) (e+2*1) -
      oneCoefficient (e+6*((↑(n+1) : Int)*1)+4*1) = 0
    simp only [Int.mul_one]
    rw [ih _ (by omega)]
    simp [oneCoefficient]
    omega

private theorem positive_extreme (n : Nat) :
    coefficient (power .positive (n+2)) (2 - 6 * (↑(n+2) : Int)) = -1 := by
  rw [power_succ, coefficient_cons, writhe_power]
  change -coefficient (power .positive (n+1)) (2 - 6 * (↑(n+2) : Int) + 2 * 1) -
    oneCoefficient (2 - 6 * (↑(n+2) : Int) + 6 * ((↑(n+1) : Int) * 1) + 4 * 1) = -1
  rw [positive_below n _ (by omega)]
  rw [show 2 - 6 * (↑(n+2) : Int) + 6 * ((↑(n+1) : Int) * 1) + 4 * 1 = 0 by omega]
  rfl

private theorem power_unit_of_coefficient (s : Sign) (n : Nat)
    (h : ∀ e, coefficient (power s n) e = oneCoefficient e) : n = 1 := by
  cases n with
  | zero =>
    have h₂ := h 2
    change coefficient [] 2 = oneCoefficient 2 at h₂
    rw [coefficient_nil] at h₂
    contradiction
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      let e : Int := 2 - 6 * (↑(n+2) : Int)
      have ne : e ≠ 0 := by dsimp [e]; omega
      have extreme : coefficient (power .positive (n+2)) e = -1 := positive_extreme n
      cases s
      · have he := h e
        rw [extreme] at he
        simp [oneCoefficient, ne] at he
      · have he := h (-e)
        rw [coefficient_mirror_power, Int.neg_neg, extreme, oneCoefficient_neg] at he
        simp [oneCoefficient, ne] at he

/-- Adding a crossing on two strands gives a shifted negative of the previous
Jones polynomial with a single monomial subtracted from the capped trace. -/
theorem jonesCoefficient_cons (c : Crossing 1) (w : BraidWord 1) (e : Int) :
    jonesCoefficient ⟨1, c :: w⟩ e =
      -jonesCoefficient ⟨1, w⟩ (e + 2 * c.sign.exponent) -
        oneCoefficient (e + 6 * (w.map fun d => d.sign.exponent).sum + 4 * c.sign.exponent) := by
  rw [jones_eq, jones_eq]
  exact coefficient_cons c w e

/-- The properties of the cancellation reductions used by the normal form. -/
private structure WordReduction (w v : BraidWord 1) : Prop where
  writhe_eq : writhe w = writhe v
  coefficient_eq : coefficient w = coefficient v
  artin : SignedArtin.Equivalent w v

private theorem WordReduction.refl (w : BraidWord 1) : WordReduction w w :=
  ⟨rfl, rfl, .refl _⟩

private theorem WordReduction.trans {w v u : BraidWord 1}
    (h₁ : WordReduction w v) (h₂ : WordReduction v u) : WordReduction w u :=
  ⟨h₁.writhe_eq.trans h₂.writhe_eq, h₁.coefficient_eq.trans h₂.coefficient_eq,
    h₁.artin.trans h₂.artin⟩

private theorem WordReduction.cons {w v : BraidWord 1}
    (h : WordReduction w v) (c : Crossing 1) : WordReduction (c :: w) (c :: v) := by
  constructor
  · rw [writhe_cons, writhe_cons, h.writhe_eq]
  · funext e
    rw [coefficient_cons, coefficient_cons, h.writhe_eq, h.coefficient_eq]
  · simpa only [List.append_nil, List.cons_append, List.nil_append] using h.artin.context [c] []

private theorem cancel_pair (s : Sign) (w : BraidWord 1) :
    WordReduction (letter s :: letter s.flip :: w) w := by
  have hs : s.flip.exponent = -s.exponent := by cases s <;> decide
  constructor
  · simp only [writhe_cons, letter, hs]
    omega
  · funext e
    rw [coefficient_cons, coefficient_cons, writhe_cons]
    simp only [letter, hs]
    have h₁ : e + 2 * s.exponent + 2 * -s.exponent = e := by omega
    have h₂ : e + 2 * s.exponent + 6 * writhe w + 4 * -s.exponent =
        e + 6 * (-s.exponent + writhe w) + 4 * s.exponent := by omega
    rw [h₁, h₂]
    omega
  · exact .step (.context [] w (.cancel 0 s))

private theorem extend_power (s t : Sign) (n : Nat) :
    ∃ u k, WordReduction (letter s :: power t n) (power u k) := by
  cases n with
  | zero => exact ⟨s, 1, .refl _⟩
  | succ n =>
    by_cases h : s = t
    · subst t
      exact ⟨s, n+2, .refl _⟩
    · have ht : t = s.flip := by cases s <;> cases t <;> simp_all [Sign.flip]
      subst t
      exact ⟨s.flip, n, cancel_pair s (power s.flip n)⟩

private theorem normal_form (w : BraidWord 1) : ∃ s n, WordReduction w (power s n) := by
  induction w with
  | nil => exact ⟨.positive, 0, .refl _⟩
  | cons c w ih =>
    obtain ⟨s, n, h⟩ := ih
    obtain ⟨t, k, hk⟩ := extend_power c.sign s n
    have hc : c = letter c.sign := by
      cases c with
      | mk i s =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    exact ⟨t, k, (h.cons c).trans (hc ▸ hk)⟩

/-- A lowest nonzero exponent below `-2` for a two-strand
braid is congruent to two modulo six in the bracket variable. -/
theorem least_negative_exponent_mod_six (w : BraidWord 1) {e : Int} (negative : e < -2)
    (nonzero : jonesCoefficient ⟨1,w⟩ e ≠ 0)
    (lowest : ∀ f < e, jonesCoefficient ⟨1,w⟩ f = 0) : e % 6 = 2 := by
  obtain ⟨sign,n,reduce⟩ := normal_form w
  rw [jones_eq,reduce.coefficient_eq] at nonzero
  have vanish (f : Int) (before : f < e) : coefficient (power sign n) f = 0 := by
    rw [← reduce.coefficient_eq,← jones_eq]
    exact lowest f before
  cases n with
  | zero =>
    change coefficient [] e ≠ 0 at nonzero
    rw [coefficient_nil] at nonzero
    simp [oneCoefficient, show e-2 ≠ 0 by omega, show e+2 ≠ 0 by omega] at nonzero
  | succ n =>
    cases sign with
    | negative =>
      rw [coefficient_mirror_power,positive_above n (-e) (by omega)] at nonzero
      contradiction
    | positive =>
      cases n with
      | zero =>
        rw [coefficient_unit_positive] at nonzero
        simp [oneCoefficient, show e ≠ 0 by omega] at nonzero
      | succ n =>
        let bottom := 2-6*(↑(n+2) : Int)
        have lower : bottom ≤ e := Int.le_of_not_gt (fun below => nonzero (positive_below (n+1) e below))
        have upper : e ≤ bottom := Int.le_of_not_gt (fun below => by
          have first := vanish bottom below
          rw [positive_extreme n] at first
          contradiction)
        have same := Int.le_antisymm upper lower
        rw [same]
        dsimp [bottom]
        omega

/-- A two-strand braid with unit Jones coefficients reduces by Artin
moves to a single signed crossing. -/
theorem artin_single_of_unit (w : BraidWord 1)
    (h : jonesCoefficient ⟨1, w⟩ = oneCoefficient) :
    ∃ s : Sign, SignedArtin.Equivalent w [⟨0,s⟩] := by
  obtain ⟨s, n, reduce⟩ := normal_form w
  have hu : n = 1 := power_unit_of_coefficient s n (fun e => by
    rw [← reduce.coefficient_eq, ← jones_eq, h])
  subst n
  exact ⟨s, reduce.artin⟩

/-- Reduce a two-strand unit-Jones word to a single signed crossing. -/
theorem single_of_unit (w : BraidWord 1) (h : jonesCoefficient ⟨1, w⟩ = oneCoefficient) :
    ∃ s : Sign, SignedArtin.Equivalent w [⟨0,s⟩] :=
  artin_single_of_unit w h

private theorem detects_two_strands (w : BraidWord 1)
    (h : jonesCoefficient ⟨1, w⟩ = oneCoefficient) : IsUnknot ⟨1, w⟩ := by
  obtain ⟨s, reduce⟩ := artin_single_of_unit w h
  exact .trans reduce.markov (.symm (.step (.stabilize [] s)))

/-- The normalized Jones polynomial detects the unknot among closures on at most
two strands. The coefficient hypothesis alone suffices on this restriction. -/
theorem detectsUnknot_of_gaps_le_one (b : Braid) (bound : b.gaps ≤ 1)
    (polynomial : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  rcases b with ⟨gaps, w⟩
  cases gaps with
  | zero =>
    cases w with
    | nil => exact .refl _
    | cons c _ => exact Fin.elim0 c.index
  | succ n =>
    have hn : n = 0 := by
      change n+1 ≤ 1 at bound
      omega
    subst n
    exact detects_two_strands w polynomial

end Jones.TwoStrand
