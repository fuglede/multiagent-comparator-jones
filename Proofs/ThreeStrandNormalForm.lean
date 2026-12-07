import Proofs.ArtinWord

/-!
# Cyclic normal forms on three strands

Write `R = σ₁σ₂`, `S = σ₁σ₂σ₁`, and `H = R³ = S²`. Central
powers of `H` are kept separate from alternating strings of `S` and
`R^{±1}`. All equalities are in the Artin quotient.
-/

namespace Jones.BurauNormalForm

open ArtinWord

private abbrev GroupWord := ArtinWord 2

def first : GroupWord := generator 0 .positive
def second : GroupWord := generator 1 .positive

def r : GroupWord := first * second
def s : GroupWord := r * first
def h : GroupWord := r * r * r

private theorem braid_relation : first * second * first = second * first * second :=
  generator_braid 0 1 (by decide)

theorem h_eq_s_mul_s : h = s * s := by
  calc
    h = (first * second * first) * (second * first * second) := by
      simp only [h, r, mul_assoc]
    _ = s * s := by rw [← braid_relation]; rfl

private theorem s_first : s * first = second * s := by
  conv =>
    lhs
    rw [s, r, braid_relation]
  simp only [s, r, mul_assoc]

private theorem s_second : s * second = first * s := by
  conv =>
    rhs
    rw [s, r, braid_relation]
  simp only [s, r, mul_assoc]

private theorem h_first : h * first = first * h := by
  rw [h_eq_s_mul_s, mul_assoc, s_first, ← mul_assoc, s_second, mul_assoc]

private theorem h_second : h * second = second * h := by
  rw [h_eq_s_mul_s, mul_assoc, s_second, ← mul_assoc, s_first, mul_assoc]

private theorem inv_commutes_right {x y : GroupWord} (commute : x * y = y * x) :
    x * y⁻¹ = y⁻¹ * x := by
  have move := congrArg (fun z => y⁻¹ * z * y⁻¹) commute
  simp only [mul_assoc, mul_inv, mul_one] at move
  rw [← mul_assoc y⁻¹, inv_mul, one_mul] at move
  exact move.symm

private theorem h_commutes (x : GroupWord) : h * x = x * h := by
  obtain ⟨w, hw⟩ := Quotient.exists_rep x
  change ofWord w = x at hw
  subst x
  induction w with
  | nil => simp
  | cons c w ih =>
    have hg : h * generator c.index c.sign = generator c.index c.sign * h := by
      have hi : c.index = 0 ∨ c.index = 1 := by
        have h := c.index.isLt
        by_cases z : c.index.val = 0
        · exact .inl (Fin.ext z)
        · exact .inr (Fin.ext (by omega))
      rcases hi with hi | hi <;> rw [hi]
      · cases c.sign
        · exact h_first
        · exact inv_commutes_right h_first
      · cases c.sign
        · exact h_second
        · exact inv_commutes_right h_second
    rw [ofWord_cons, ← mul_assoc, hg, mul_assoc, ih, ← mul_assoc]

private def powers (x : GroupWord) : Nat → GroupWord
  | 0 => 1
  | k + 1 => powers x k * x

private theorem powers_commute {x y : GroupWord} (commute : x * y = y * x) (k : Nat) :
    powers x k * y = y * powers x k := by
  induction k with
  | zero => simp [powers]
  | succ k ih =>
    rw [powers, mul_assoc, commute, ← mul_assoc, ih, mul_assoc]

/-- An integral power of the positive full twist. -/
def fullTwists : Int → GroupWord
  | .ofNat k => powers h k
  | .negSucc k => powers h⁻¹ (k + 1)

@[simp] theorem fullTwists_zero : fullTwists 0 = 1 := rfl

theorem fullTwists_commutes (d : Int) (x : GroupWord) : fullTwists d * x = x * fullTwists d := by
  cases d
  · exact powers_commute (h_commutes x) _
  · exact powers_commute (inv_commutes_right (h_commutes x).symm).symm _

theorem fullTwists_add_one (d : Int) : fullTwists (d + 1) = fullTwists d * h := by
  cases d with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change 1 = (1 * h⁻¹) * h
      simp
    | succ k =>
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega]
      change powers h⁻¹ (k + 1) = (powers h⁻¹ (k + 1) * h⁻¹) * h
      rw [mul_assoc, inv_mul, mul_one]

theorem fullTwists_sub_one (d : Int) : fullTwists (d - 1) = fullTwists d * h⁻¹ := by
  have move := fullTwists_add_one (d - 1)
  rw [show d - 1 + 1 = d by omega] at move
  rw [move, mul_assoc, mul_inv, mul_one]

private theorem r_r : r * r = h * r⁻¹ := by
  rw [h, mul_assoc (r * r), mul_inv, mul_one]

private theorem rInv_rInv : r⁻¹ * r⁻¹ = h⁻¹ * r := by
  simp only [h, inv_mul_rev]
  rw [mul_assoc, mul_assoc r⁻¹ r⁻¹ r, inv_mul, mul_one]

private theorem sInv : s⁻¹ = h⁻¹ * s := by
  simp only [h_eq_s_mul_s, inv_mul_rev]
  rw [mul_assoc, inv_mul, mul_one]

private theorem first_eq : first = r⁻¹ * s := by
  rw [s, ← mul_assoc, inv_mul, one_mul]

private theorem second_eq : second = s * r⁻¹ := by
  rw [s, r, inv_mul_rev, braid_relation]
  simp only [mul_assoc]
  rw [← mul_assoc second second⁻¹ first⁻¹, mul_inv, one_mul, mul_inv, mul_one]

/-- Noncentral representatives of the cyclic factors in order two and three. -/
inductive Factor where
  | orderTwo
  | orderThree
  | orderThreeInv
  deriving DecidableEq

def Factor.value : Factor → GroupWord
  | .orderTwo => s
  | .orderThree => r
  | .orderThreeInv => r⁻¹

def Factor.isOrderTwo : Factor → Bool
  | .orderTwo => true
  | _ => false

/-- Multiply the factors from left to right. -/
def evaluate : List Factor → GroupWord
  | [] => 1
  | a :: xs => a.value * evaluate xs

private theorem evaluate_append (xs ys : List Factor) :
    evaluate (xs ++ ys) = evaluate xs * evaluate ys := by
  induction xs with
  | nil => simp [evaluate]
  | cons a xs ih => simp only [List.cons_append, evaluate, ih, mul_assoc]

/-- Neighbors come from different cyclic factors. -/
def Alternating : List Factor → Prop
  | [] | [_] => True
  | a :: b :: xs => a.isOrderTwo ≠ b.isOrderTwo ∧ Alternating (b :: xs)

private theorem alternate_tail {x : Factor} {xs : List Factor}
    (h : Alternating (x :: xs)) : Alternating xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

private theorem alt_cons {a b : Factor} {xs : List Factor}
    (h : a.isOrderTwo ≠ b.isOrderTwo) (alt : Alternating (b :: xs)) :
    Alternating (a :: b :: xs) := ⟨h, alt⟩

private abbrev Form := Int × List Factor

private def Form.value (f : Form) : GroupWord :=
  fullTwists f.1 * evaluate f.2

private def prepend (a : Factor) (f : Form) : Form :=
  match a, f.2 with
  | .orderTwo, .orderTwo :: xs => (f.1 + 1, xs)
  | .orderThree, .orderThree :: xs => (f.1 + 1, .orderThreeInv :: xs)
  | .orderThreeInv, .orderThreeInv :: xs => (f.1 - 1, .orderThree :: xs)
  | .orderThree, .orderThreeInv :: xs | .orderThreeInv, .orderThree :: xs => (f.1, xs)
  | _, xs => (f.1, a :: xs)

private theorem prepend_alt (a : Factor) (f : Form) (alt : Alternating f.2) :
    Alternating (prepend a f).2 := by
  obtain ⟨d, xs⟩ := f
  cases xs with
  | nil => cases a <;> trivial
  | cons b xs =>
    cases a <;> cases b <;>
      first
      | exact alternate_tail alt
      | exact alt_cons (by decide) alt
      | cases xs with
        | nil => trivial
        | cons c xs => exact alt

private theorem prepend_value (a : Factor) (f : Form) :
    (prepend a f).value = a.value * f.value := by
  obtain ⟨d, xs⟩ := f
  change (prepend a (d, xs)).value = a.value * (fullTwists d * evaluate xs)
  rw [← mul_assoc, ← fullTwists_commutes, mul_assoc]
  cases xs with
  | nil => cases a <;> rfl
  | cons b xs =>
    cases a <;> cases b <;>
      simp only [prepend, Form.value, evaluate, Factor.value]
    · rw [fullTwists_add_one, mul_assoc, h_eq_s_mul_s, mul_assoc]
    · rw [fullTwists_add_one, mul_assoc, ← mul_assoc h, ← r_r, mul_assoc]
    · rw [← mul_assoc r, mul_inv, one_mul]
    · rw [← mul_assoc r⁻¹, inv_mul, one_mul]
    · rw [fullTwists_sub_one, mul_assoc, ← mul_assoc h⁻¹, ← rInv_rInv, mul_assoc]

private def prependFactors (xs : List Factor) (f : Form) : Form :=
  xs.foldr prepend f

private theorem prependFactors_alt (xs : List Factor) (f : Form) (alt : Alternating f.2) :
    Alternating (prependFactors xs f).2 := by
  induction xs with
  | nil => exact alt
  | cons a xs ih => exact prepend_alt _ _ ih

private theorem prependFactors_value (xs : List Factor) (f : Form) :
    (prependFactors xs f).value = evaluate xs * f.value := by
  induction xs with
  | nil => simp [prependFactors, evaluate]
  | cons a xs ih =>
    change (prepend a (prependFactors xs f)).value = _
    rw [prepend_value, ih, evaluate, mul_assoc]

private def crossingFactors (c : Crossing 2) : List Factor :=
  if c.index.val = 0 then
    match c.sign with
    | .positive => [.orderThreeInv, .orderTwo]
    | .negative => [.orderTwo, .orderThree]
  else
    match c.sign with
    | .positive => [.orderTwo, .orderThreeInv]
    | .negative => [.orderThree, .orderTwo]

private def decrement (f : Form) : Form := (f.1 - 1, f.2)

private theorem decrement_value (f : Form) : (decrement f).value = h⁻¹ * f.value := by
  obtain ⟨d, xs⟩ := f
  simp only [decrement, Form.value, fullTwists_sub_one, mul_assoc]
  rw [← mul_assoc, fullTwists_commutes d, mul_assoc]

private def normalize : BraidWord 2 → Form
  | [] => (0, [])
  | c :: w =>
    let f := prependFactors (crossingFactors c) (normalize w)
    match c.sign with
    | .positive => f
    | .negative => decrement f

private theorem normalize_alt (w : BraidWord 2) : Alternating (normalize w).2 := by
  induction w with
  | nil => trivial
  | cons c w ih =>
    cases hs : c.sign <;>
      simpa only [normalize, hs, decrement] using prependFactors_alt (crossingFactors c) (normalize w) ih

private theorem normalize_value (w : BraidWord 2) : (normalize w).value = ofWord w := by
  induction w with
  | nil => simp [normalize, Form.value, evaluate]
  | cons c w ih =>
    have hi : c.index = 0 ∨ c.index = 1 := by
      have h := c.index.isLt
      by_cases z : c.index.val = 0
      · exact .inl (Fin.ext z)
      · exact .inr (Fin.ext (by omega))
    cases hs : c.sign
    · simp only [normalize, hs, prependFactors_value, ih, ofWord_cons]
      rcases hi with hi | hi
      · simp [crossingFactors, hi, hs, evaluate, Factor.value]
        change (r⁻¹ * s) * ofWord w = first * ofWord w
        rw [← first_eq]
      · simp [crossingFactors, hi, hs, evaluate, Factor.value]
        change (s * r⁻¹) * ofWord w = second * ofWord w
        rw [← second_eq]
    · simp only [normalize, hs, decrement_value, prependFactors_value, ih, ofWord_cons]
      rcases hi with hi | hi
      · simp only [crossingFactors, hi, hs, Fin.val_zero, ↓reduceIte, evaluate, Factor.value, mul_one]
        change h⁻¹ * ((s * r) * ofWord w) = first⁻¹ * ofWord w
        rw [← mul_assoc, ← mul_assoc, ← sInv, ← inv_inv r, ← inv_mul_rev]
        simp only [← first_eq]
      · simp only [crossingFactors, hi, hs, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, evaluate,
          Factor.value, mul_one]
        change h⁻¹ * ((r * s) * ofWord w) = second⁻¹ * ofWord w
        have hc : h⁻¹ * r = r * h⁻¹ := (inv_commutes_right (h_commutes r).symm).symm
        rw [← mul_assoc, ← mul_assoc, hc, mul_assoc r, ← sInv]
        have hinv := congrArg (Inv.inv) second_eq
        rw [inv_mul_rev, inv_inv] at hinv
        rw [← hinv]

/-- Every word is an Artin-equivalent central power times an alternating word. -/
theorem exists_alternating_form (w : BraidWord 2) :
    ∃ (d : Int) (xs : List Factor), Alternating xs ∧ ofWord w = fullTwists d * evaluate xs :=
  ⟨(normalize w).1, (normalize w).2, normalize_alt w, (normalize_value w).symm⟩

/-- Two-word blocks `R⁻¹S` and `RS`, the lifts of the two shears at
`t = -1`. A true bit denotes `R⁻¹S`. -/
def blocks : List Bool → List Factor
  | [] => []
  | b :: bs => (if b then .orderThreeInv else .orderThree) :: .orderTwo :: blocks bs

inductive Shape where
  | empty
  | single (x : Factor)
  | paired (steps : List Bool)

def Shape.factors : Shape → List Factor
  | .empty => []
  | .single x => [x]
  | .paired steps => blocks steps

private theorem eq_orderTwo {a : Factor} (h : a.isOrderTwo = true) : a = .orderTwo := by
  cases a <;> simp [Factor.isOrderTwo] at h ⊢

private theorem choose_orderThree {a : Factor} (h : a.isOrderTwo = false) :
    ∃ b : Bool, (if b then Factor.orderThreeInv else .orderThree) = a := by
  cases a
  · simp [Factor.isOrderTwo] at h
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private theorem alt_prefix (xs : List Factor) (z : Factor) (hh : Alternating (xs ++ [z])) :
    Alternating xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b xs => exact ⟨hh.1, ih hh.2⟩

private theorem alt_snoc (xs : List Factor) (a b : Factor)
    (alt : Alternating (xs ++ [a])) (different : a.isOrderTwo ≠ b.isOrderTwo) :
    Alternating (xs ++ [a, b]) := by
  induction xs with
  | nil => exact alt_cons different trivial
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨alt.1, ih alt.2⟩
    | cons y ys => exact ⟨alt.1, ih alt.2⟩

private theorem alt_to_blocks (a : Factor) (middle : List Factor)
    (ha : a.isOrderTwo = false) (alt : Alternating (a :: (middle ++ [.orderTwo]))) :
    ∃ bits, a :: (middle ++ [.orderTwo]) = blocks bits := by
  obtain ⟨bit, hbit⟩ := choose_orderThree ha
  cases middle with
  | nil => exact ⟨[bit], by simp [blocks, hbit]⟩
  | cons b rest =>
    have hab : a.isOrderTwo ≠ b.isOrderTwo := alt.1
    have hb : b = .orderTwo := by
      apply eq_orderTwo
      cases h : b.isOrderTwo
      · exact (hab (ha.trans h.symm)).elim
      · rfl
    subst b
    cases rest with
    | nil => exact (alt.2.1 rfl).elim
    | cons c middle =>
      have hc : c.isOrderTwo = false := by
        cases hh : c.isOrderTwo
        · rfl
        · exact (alt.2.1 (show Factor.orderTwo.isOrderTwo = c.isOrderTwo from hh.symm)).elim
      obtain ⟨bs, hbs⟩ := alt_to_blocks c middle hc alt.2.2
      refine ⟨bit :: bs, ?_⟩
      simpa only [blocks, hbit, List.cons_append] using
        congrArg (fun tail => a :: .orderTwo :: tail) hbs
termination_by middle.length

private theorem cyclic_append (d : Int) (xs ys : List Factor) :
    Cyclic (fullTwists d * evaluate (xs ++ ys)) (fullTwists d * evaluate (ys ++ xs)) := by
  have move := Cyclic.cycle (fullTwists d * evaluate xs) (evaluate ys)
  rw [← mul_assoc (evaluate ys), ← fullTwists_commutes d (evaluate ys), mul_assoc,
    mul_assoc] at move
  simpa only [evaluate_append] using move

private theorem prepend_shrinks (d : Int) (z a : Factor) (mid : List Factor)
    (same : z.isOrderTwo = a.isOrderTwo) :
    (prepend z (d, a :: mid)).2.length < (a :: (mid ++ [z])).length := by
  cases z <;> cases a <;> simp [Factor.isOrderTwo, prepend] at same ⊢ <;> omega

private theorem cyclic_form (d : Int) (xs : List Factor) (alt : Alternating xs) :
    ∃ (e : Int) (shape : Shape), Cyclic (fullTwists d * evaluate xs) (fullTwists e * evaluate shape.factors) := by
  cases xs with
  | nil => exact ⟨d, .empty, .refl _⟩
  | cons a rest =>
    by_cases hrest : rest = []
    · subst rest
      exact ⟨d, .single a, .refl _⟩
    · let z := rest.getLast hrest
      let mid := rest.dropLast
      have decomp : rest = mid ++ [z] := (List.dropLast_concat_getLast hrest).symm
      by_cases boundary : z.isOrderTwo = a.isOrderTwo
      · let f := prepend z (d, a :: mid)
        have short : f.2.length < (a :: rest).length := by
          rw [decomp]
          exact prepend_shrinks d z a mid boundary
        have alt' : Alternating f.2 := prepend_alt _ _
          (alt_prefix (a :: mid) z (by simpa only [decomp, List.cons_append] using alt))
        have reduced : Cyclic (fullTwists d * evaluate (a :: rest)) f.value := by
          rw [decomp, prepend_value]
          have move := (cyclic_append d (a :: mid) [z])
          simp only [List.cons_append, List.nil_append, evaluate] at move
          rw [← mul_assoc (fullTwists d) z.value, fullTwists_commutes d z.value,
            mul_assoc z.value] at move
          simpa only [evaluate, Form.value, mul_assoc] using move
        obtain ⟨e, shape, move⟩ := cyclic_form f.1 f.2 alt'
        exact ⟨e, shape, reduced.trans move⟩
      · cases ha : a.isOrderTwo
        · have hz : z = .orderTwo := by
            apply eq_orderTwo
            cases hz : z.isOrderTwo
            · exact (boundary (hz.trans ha.symm)).elim
            · rfl
          have alt' : Alternating (a :: (mid ++ [.orderTwo])) := by simpa only [decomp, hz] using alt
          obtain ⟨bits, eq⟩ := alt_to_blocks a mid ha alt'
          rw [decomp, hz, eq]
          exact ⟨d, .paired bits, .refl _⟩
        · have aEq : a = .orderTwo := eq_orderTwo ha
          subst a
          cases rest with
          | nil => contradiction
          | cons b tail =>
            have hb : b.isOrderTwo = false := by
              have diff : Factor.orderTwo.isOrderTwo ≠ b.isOrderTwo := alt.1
              cases h : b.isOrderTwo
              · rfl
              · exact (diff (show Factor.orderTwo.isOrderTwo = b.isOrderTwo from h.symm)).elim
            have tailAlt := alternate_tail alt
            have rotatedAlt : Alternating ((b :: tail) ++ [.orderTwo]) := by
              rw [decomp]
              simpa [List.append_assoc] using alt_snoc mid z .orderTwo
                (by simpa only [decomp] using tailAlt) (fun h => boundary (h.trans ha))
            obtain ⟨bits, eq⟩ := alt_to_blocks b tail hb rotatedAlt
            have move := cyclic_append d [.orderTwo] (b :: tail)
            exact ⟨d, .paired bits, by simpa only [List.cons_append, List.nil_append, eq, Shape.factors]
              using move⟩
termination_by xs.length
decreasing_by
  simp_all
  exact short

/-- The normal form sufficient for classifying small traces follows by
combining neighboring letters and cyclically reducing the endpoints. -/
theorem exists_cyclic_form (w : BraidWord 2) :
    ∃ (d : Int) (shape : Shape),
      Cyclic (ofWord w) (fullTwists d * evaluate shape.factors) := by
  obtain ⟨d, xs, alt, eq⟩ := exists_alternating_form w
  rw [eq]
  exact cyclic_form d xs alt

private theorem upper_block : evaluate (blocks [true]) = first := by
  simp only [blocks, ite_true, evaluate, Factor.value, mul_one]
  exact first_eq.symm

private theorem lower_block : evaluate (blocks [false]) = h * second⁻¹ := by
  simp only [blocks, Bool.false_eq_true, ite_false, evaluate, Factor.value, mul_one]
  rw [second_eq, inv_mul_rev, inv_inv, ← mul_assoc, h_commutes r, mul_assoc]
  rw [h_eq_s_mul_s, mul_assoc s s, mul_inv, mul_one]

/-- A run of upper blocks is an ordinary positive generator power. -/
theorem evaluate_uniform_upper_blocks (k : Nat) :
    evaluate (blocks (List.replicate k true)) = ofWord (List.replicate k ⟨0,.positive⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,
      show blocks (true :: List.replicate k true) = blocks [true] ++ blocks (List.replicate k true) from rfl,
      evaluate_append,upper_block,ih,ArtinWord.ofWord_cons]
    rfl

/-- Each lower block contributes a full twist and a negative generator. -/
theorem fullTwists_uniform_lower_blocks (d : Int) (k : Nat) :
    fullTwists d * evaluate (blocks (List.replicate k false)) =
      fullTwists (d+(k : Int)) * ofWord (List.replicate k ⟨1,.negative⟩) := by
  induction k generalizing d with
  | zero => exact (mul_one _).trans (by rw [Int.natCast_zero,Int.add_zero]; exact (mul_one _).symm)
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,
      show blocks (false :: List.replicate k false) = blocks [false] ++ blocks (List.replicate k false) from rfl,
      evaluate_append,lower_block,ArtinWord.ofWord_cons]
    calc
      _ = second⁻¹ * (fullTwists (d+1) * evaluate (blocks (List.replicate k false))) := by
        rw [← mul_assoc,← mul_assoc,← fullTwists_add_one,fullTwists_commutes (d+1) second⁻¹,mul_assoc]
      _ = _ := by
        rw [ih (d+1),← mul_assoc,← fullTwists_commutes (d+1+(k : Int)) second⁻¹,mul_assoc,
          show d+1+(k : Int) = d+((k+1 : Nat) : Int) by omega]
        rfl

/-- The two generators of the same sign are cyclically equivalent
in the same full-twist coset. -/
theorem fullTwists_same_sign_generators_cyclic (d : Int) (sign : Sign) :
    Cyclic (fullTwists d * generator 0 sign) (fullTwists d * generator 1 sign) := by
  let x := generator (0 : Fin 2) sign
  let y := generator (1 : Fin 2) sign
  let f := fullTwists d
  have swap : s*x = y*s := by
    cases sign
    · exact s_first
    · change s*first⁻¹ = second⁻¹*s
      calc
        s*first⁻¹ = (second⁻¹*second)*(s*first⁻¹) := by rw [inv_mul,one_mul]
        _ = second⁻¹*((second*s)*first⁻¹) := by simp only [mul_assoc]
        _ = second⁻¹*((s*first)*first⁻¹) := by rw [s_first]
        _ = second⁻¹*s := by rw [mul_assoc s first,mul_inv,mul_one]
  have source : (f*s)*(x*s⁻¹) = f*y := by
    calc
      (f*s)*(x*s⁻¹) = (f*(s*x))*s⁻¹ := by simp only [mul_assoc]
      _ = (f*(y*s))*s⁻¹ := by rw [swap]
      _ = f*y := by rw [mul_assoc f,mul_assoc y,mul_inv,mul_one]
  have target : (x*s⁻¹)*(f*s) = f*x := by
    calc
      (x*s⁻¹)*(f*s) = x*((s⁻¹*f)*s) := by simp only [mul_assoc]
      _ = x*((f*s⁻¹)*s) := by rw [fullTwists_commutes d s⁻¹]
      _ = x*f := by rw [mul_assoc f,inv_mul,mul_one]
      _ = f*x := (fullTwists_commutes d x).symm
  have move := Cyclic.cycle (f*s) (x*s⁻¹)
  rw [source,target] at move
  exact move.symm

private theorem mixed_blocks_value (d : Int) :
    fullTwists d * evaluate (blocks [true, false]) = fullTwists (d + 1) * (first * second⁻¹) := by
  rw [show blocks [true, false] = blocks [true] ++ blocks [false] from rfl,
    evaluate_append, upper_block, lower_block, ← mul_assoc first, ← h_commutes first,
    mul_assoc h, fullTwists_add_one, mul_assoc (fullTwists d)]

/-- Two distinct shear blocks give a full twist times the mixed-sign pair,
up to cycling. -/
theorem mixed_blocks_form (d : Int) (u v : Bool) (different : u ≠ v) :
    Cyclic (fullTwists d * evaluate (blocks [u, v]))
      (fullTwists (d + 1) * (first * second⁻¹)) := by
  cases u <;> cases v
  · contradiction
  · have rotate := cyclic_append d (blocks [false]) (blocks [true])
    change Cyclic (fullTwists d * evaluate (blocks [false, true]))
      (fullTwists d * evaluate (blocks [true, false])) at rotate
    simpa only [mixed_blocks_value] using rotate
  · rw [mixed_blocks_value]
    exact .refl _
  · contradiction

end Jones.BurauNormalForm
