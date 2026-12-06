import Proofs.FourStrandSmoothing
import Proofs.BraidMirror
import Init.Grind

/-!
# The two nontrivial four-strand Temperley–Lieb blocks

The three-dimensional block acts on one-cup states. It discards terms
that acquire a second cup. The two-dimensional block acts on the two
fully paired states. Its first and third generators coincide.
-/

namespace Jones.TL₄

open Lean.Grind

variable {K : Type} [CommRing K]

abbrev Column3 (K : Type) := Fin 3 → K
abbrev Column2 (K : Type) := Pairing → K

/-- A column supported at a single basis index. -/
def supported [DecidableEq I] (p : I) (x : K) (j : I) : K :=
  if j = p then x else 0

private def pair3 (d : K) (q : Fin 3) (u : Column3 K) : K :=
  d * u q + if q.val = 1 then u 0 + u 2 else u 1

private def pair2 (d : K) (q : Pairing) (u : Column2 K) : K :=
  match q with
  | .parallel => d * u .parallel + u .nested
  | .nested => d * u .nested + u .parallel

private def pairing3 (d : K) (q p : Fin 3) : K :=
  if q = p then d else if disjoint q p then 0 else 1

private def pairing2 (d : K) (q p : Pairing) : K := if q = p then d else 1

private theorem pair3_supported (d : K) (q p : Fin 3) (x : K) :
    pair3 d q (supported p x) = pairing3 d q p * x := by
  rcases fin_three q with rfl | rfl | rfl <;> rcases fin_three p with rfl | rfl | rfl <;>
    simp [pair3, supported, pairing3, disjoint] <;> grind

private theorem pair2_supported (d : K) (q p : Pairing) (x : K) :
    pair2 d q (supported p x) = pairing2 d q p * x := by
  cases q <;> cases p <;> simp [pair2, supported, pairing2] <;> grind

private theorem complete_eq (q i : Fin 3) :
    complete q = complete i ↔ q = i ∨ disjoint q i = true := by
  rcases fin_three q with rfl | rfl | rfl <;> rcases fin_three i with rfl | rfl | rfl <;> decide

private theorem complete_of_disjoint (q i : Fin 3) (h : disjoint q i = true) :
    complete i = .parallel := by
  rcases fin_three q with rfl | rfl | rfl <;> rcases fin_three i with rfl | rfl | rfl <;>
    simp [complete, disjoint] at h ⊢

/-- Cap-and-cup operator on the one-cup block. -/
def cap3 (d : K) (i : Fin 3) (u : Column3 K) : Column3 K :=
  supported i (pair3 d i u)

/-- Cap-and-cup operator on the fully paired block. -/
def cap2 (d : K) (i : Fin 3) (u : Column2 K) : Column2 K :=
  supported (complete i) (pair2 d (complete i) u)

/-- The basis convention for the reduced Burau generators has a nontrivial
row at the smaller endpoint of the crossing. -/
def burauGenerator (t ti : K) (c : Crossing 3) (u : Column3 K) : Column3 K := fun j =>
  if j = c.index then
    let left := if j.val = 0 then 0 else if j.val = 1 then u 0 else u 1
    let right := if j.val = 2 then 0 else if j.val = 1 then u 2 else u 1
    match c.sign with
    | .positive => t * left - t * u j + right
    | .negative => left - ti * u j + ti * right
  else u j

/-- The quotient on three-strand generators identifies the first and third
generators of the four-strand braid. -/
def foldCrossing (c : Crossing 3) : Crossing 2 :=
  ⟨if c.index.val = 1 then 1 else 0, c.sign⟩

/-- The two-dimensional Burau generator in the fully paired basis. -/
def burauGenerator2 (t ti : K) (c : Crossing 2) (u : Column2 K) : Column2 K :=
  if c.index.val = 0 then
    match c.sign with
    | .positive => fun j => match j with
      | .parallel => -(t * u .parallel) + u .nested
      | .nested => u .nested
    | .negative => fun j => match j with
      | .parallel => -(ti * u .parallel) + ti * u .nested
      | .nested => u .nested
  else
    match c.sign with
    | .positive => fun j => match j with
      | .parallel => u .parallel
      | .nested => t * u .parallel - t * u .nested
    | .negative => fun j => match j with
      | .parallel => u .parallel
      | .nested => u .parallel - ti * u .nested

private def scale3 (qi : K) (u : Column3 K) (j : Fin 3) : K := qi ^ j.val * u j

private def scale2 (qi : K) (u : Column2 K) (j : Pairing) : K :=
  match j with
  | .parallel => u j
  | .nested => qi * u j

def generatorWeight (q qi : K) : Sign → K
  | .positive => qi
  | .negative => q

/-- Diagonal rescaling takes the one-cup matrices to reduced Burau matrices
at `t = qi²`. Here `q` is the inverse of `qi`. -/
theorem oneCup_burauGenerator (q qi : K) (h : q * qi = 1) (c : Crossing 3) (u : Column3 K) :
    scale3 qi (fun j => u j + generatorWeight q qi c.sign * cap3 (-q - qi) c.index u j) =
      burauGenerator (qi ^ 2) (q ^ 2) c (scale3 qi u) := by
  obtain ⟨i, s⟩ := c
  funext j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    cases s <;>
    simp [scale3, generatorWeight, cap3, pair3, supported, burauGenerator] <;> grind

/-- The fully paired block is the reduced two-dimensional Burau action on
the folded braid, in the same diagonal basis convention. -/
theorem fullyPaired_burauGenerator (q qi : K) (h : q * qi = 1) (c : Crossing 3) (u : Column2 K) :
    scale2 qi (fun j => u j + generatorWeight q qi c.sign * cap2 (-q - qi) c.index u j) =
      burauGenerator2 (qi ^ 2) (q ^ 2) (foldCrossing c) (scale2 qi u) := by
  obtain ⟨i, s⟩ := c
  funext j
  rcases fin_three i with rfl | rfl | rfl <;> cases j <;> cases s <;>
    simp [scale2, generatorWeight, cap2, pair2, complete, supported, foldCrossing, burauGenerator2] <;> grind

/-- The product of standard three-dimensional reduced Burau generators. -/
def burauWord (t ti : K) : BraidWord 3 → Column3 K → Column3 K
  | [], u => u
  | c :: w, u => burauGenerator t ti c (burauWord t ti w u)

/-- The product of two-dimensional Burau generators after folding. -/
def foldedBurauWord (t ti : K) : BraidWord 3 → Column2 K → Column2 K
  | [], u => u
  | c :: w, u => burauGenerator2 t ti (foldCrossing c) (foldedBurauWord t ti w u)

private theorem cap3_scale (d a : K) (i : Fin 3) (u : Column3 K) (j : Fin 3) :
    cap3 d i (fun k => a * u k) j = a * cap3 d i u j := by
  by_cases hj : j = i <;> by_cases hi : i.val = 1 <;> simp [cap3, supported, pair3, hj, hi] <;> grind

private theorem cap2_scale (d a : K) (i : Fin 3) (u : Column2 K) (j : Pairing) :
    cap2 d i (fun k => a * u k) j = a * cap2 d i u j := by
  cases j <;> cases complete i <;> simp [cap2, supported, pair2] <;> grind

private def action3 (d : K) : Matching → Column3 K → Column3 K
  | .through, u => u
  | .oneCup p q, u => supported p (pair3 d q u)
  | .twoCups _ _, _ => fun _ => 0

private def action2 (d : K) : Matching → Column2 K → Column2 K
  | .through, u => u
  | .oneCup p q, u => supported (complete p) (pair2 d (complete q) u)
  | .twoCups p q, u => supported p (d * pair2 d q u)

private theorem action3_cup (d : K) (m : Matching) (i : Fin 3) (u : Column3 K) (j : Fin 3) :
    action3 d m (cap3 d i u) j = d ^ (appendCup m i).1 * action3 d (appendCup m i).2 u j := by
  cases m with
  | through => simp [appendCup, action3, cap3, Semiring.pow_zero, Semiring.one_mul]
  | oneCup p q =>
    by_cases h : q = i
    · subst q
      simp only [appendCup, action3, cap3, pair3_supported, pairing3, ↓reduceIte]
      by_cases hj : j = p <;> simp [supported, hj] <;> grind
    · by_cases sep : disjoint q i = true
      · simp [appendCup, h, sep, action3, cap3, pair3_supported, pairing3, supported] <;> grind
      · simp [appendCup, h, sep, action3, cap3, pair3_supported, pairing3, Semiring.pow_zero, Semiring.one_mul]
  | twoCups p q =>
    simp [appendCup, action3, Semiring.mul_zero]

private theorem action2_cup (d : K) (m : Matching) (i : Fin 3) (u : Column2 K) (j : Pairing) :
    action2 d m (cap2 d i u) j = d ^ (appendCup m i).1 * action2 d (appendCup m i).2 u j := by
  cases m with
  | through => simp [appendCup, action2, cap2, Semiring.pow_zero, Semiring.one_mul]
  | oneCup p q =>
    by_cases h : q = i
    · subst q
      simp only [appendCup, action2, cap2, pair2_supported, pairing2, ↓reduceIte]
      by_cases hj : j = complete p <;> simp [supported, hj] <;> grind
    · by_cases sep : disjoint q i = true
      · have hc := (complete_eq q i).2 (.inr sep)
        have hi := complete_of_disjoint q i sep
        simp [appendCup, h, sep, action2, cap2, pair2_supported, pairing2, hc, hi, Semiring.pow_zero, Semiring.one_mul]
      · have hc : complete q ≠ complete i := fun eq => ((complete_eq q i).1 eq).elim h sep
        simp [appendCup, h, sep, action2, cap2, pair2_supported, pairing2, hc, Semiring.pow_zero, Semiring.one_mul]
  | twoCups p q =>
    by_cases h : q = complete i <;> by_cases hj : j = p <;>
      simp [appendCup, action2, cap2, pair2_supported, pairing2, supported, h, hj] <;> grind

private theorem action3_linear (d : K) (m : Matching) (a : K) (u v : Column3 K) (j : Fin 3) :
    action3 d m (fun k => u k + a * v k) j = action3 d m u j + a * action3 d m v j := by
  cases m with
  | through => rfl
  | twoCups p q => simp [action3, Semiring.mul_zero, Semiring.add_zero]
  | oneCup p q =>
    by_cases hj : j = p <;> by_cases hq : q.val = 1 <;>
      simp [action3, supported, pair3, hj, hq] <;> grind

private theorem action2_linear (d : K) (m : Matching) (a : K) (u v : Column2 K) (j : Pairing) :
    action2 d m (fun k => u k + a * v k) j = action2 d m u j + a * action2 d m v j := by
  cases m with
  | through => rfl
  | oneCup p q =>
    cases j <;> cases complete p <;> cases complete q <;>
      simp [action2, supported, pair2] <;> grind
  | twoCups p q =>
    cases j <;> cases p <;> cases q <;> simp [action2, supported, pair2] <;> grind

/-- Word action on the one-cup block. The weights multiply the cap terms. -/
def word3 (d : K) (weight : Sign → K) : BraidWord 3 → Column3 K → Column3 K
  | [], u => u
  | c :: w, u => fun j =>
    let tail := word3 d weight w u
    tail j + weight c.sign * cap3 d c.index tail j

/-- Word action on the fully paired block. -/
def word2 (d : K) (weight : Sign → K) : BraidWord 3 → Column2 K → Column2 K
  | [], u => u
  | c :: w, u => fun j =>
    let tail := word2 d weight w u
    tail j + weight c.sign * cap2 d c.index tail j

private def diagonal3 (d : K) (weight : Sign → K) (m : Matching) (w : BraidWord 3) (j : Fin 3) : K :=
  action3 d m (word3 d weight w (supported j 1)) j

private def diagonal2 (d : K) (weight : Sign → K) (m : Matching) (w : BraidWord 3) (j : Pairing) : K :=
  action2 d m (word2 d weight w (supported j 1)) j

private def trace3 (d : K) (weight : Sign → K) (m : Matching) (w : BraidWord 3) : K :=
  diagonal3 d weight m w 0 + diagonal3 d weight m w 1 + diagonal3 d weight m w 2

private def trace2 (d : K) (weight : Sign → K) (m : Matching) (w : BraidWord 3) : K :=
  diagonal2 d weight m w .parallel + diagonal2 d weight m w .nested

def burauTrace (d : K) (weight : Sign → K) (w : BraidWord 3) : K := trace3 d weight .through w

def pairedTrace (d : K) (weight : Sign → K) (w : BraidWord 3) : K := trace2 d weight .through w

private theorem word3_scale (d : K) (weight : Sign → K) (w : BraidWord 3) (a : K) (u : Column3 K) :
    word3 d weight w (fun k => a * u k) = fun j => a * word3 d weight w u j := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    funext j
    simp only [word3, ih, cap3_scale]
    grind

private theorem word2_scale (d : K) (weight : Sign → K) (w : BraidWord 3) (a : K) (u : Column2 K) :
    word2 d weight w (fun k => a * u k) = fun j => a * word2 d weight w u j := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    funext j
    simp only [word2, ih, cap2_scale]
    grind

private theorem word3_conj (q qi : K) (h : q * qi = 1) (w : BraidWord 3) (u : Column3 K) :
    scale3 qi (word3 (-q - qi) (generatorWeight q qi) w u) =
      burauWord (qi ^ 2) (q ^ 2) w (scale3 qi u) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [word3, burauWord, oneCup_burauGenerator q qi h, ih]

private theorem word2_conj (q qi : K) (h : q * qi = 1) (w : BraidWord 3) (u : Column2 K) :
    scale2 qi (word2 (-q - qi) (generatorWeight q qi) w u) =
      foldedBurauWord (qi ^ 2) (q ^ 2) w (scale2 qi u) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [word2, foldedBurauWord, fullyPaired_burauGenerator q qi h, ih]

private theorem supported_scale {I : Type} [DecidableEq I] (scale : I → K) (a : K) (j : I) (k : I) :
    scale k * supported j a k = supported j (scale j * a) k := by
  by_cases h : k = j <;> simp [supported, h, Semiring.mul_zero]

private theorem diagonal_conj {I : Type} [DecidableEq I] (scale : I → K) (inv : K) (j : I)
    (inverse : scale j * inv = 1) (f g : (I → K) → (I → K))
    (linear : f (fun k => inv * supported j 1 k) = fun k => inv * f (supported j 1) k)
    (conj : ∀ u k, scale k * f u k = g (fun l => scale l * u l) k) :
    f (supported j 1) j = g (supported j 1) j := by
  have b : supported j inv = fun k => inv * supported j 1 k := by
    funext k
    by_cases h : k = j <;> simp [supported, h, Semiring.mul_one, Semiring.mul_zero]
  have changeBasis : (fun k => scale k * supported j inv k) = supported j 1 := by
    funext k
    rw [supported_scale, inverse]
  have move := conj (supported j inv) j
  rw [changeBasis, b, linear, ← Semiring.mul_assoc, inverse, Semiring.one_mul] at move
  exact move

/-- The conventional reduced Burau trace at `t` with inverse `ti`. -/
def standardBurauTrace (t ti : K) (w : BraidWord 3) : K :=
  burauWord t ti w (supported 0 1) 0 +
    burauWord t ti w (supported 1 1) 1 +
    burauWord t ti w (supported 2 1) 2

/-- The conventional two-dimensional Burau trace after folding the first
and third generators to the same crossing. -/
def foldedBurauTrace (t ti : K) (w : BraidWord 3) : K :=
  foldedBurauWord t ti w (supported .parallel 1) .parallel +
    foldedBurauWord t ti w (supported .nested 1) .nested

theorem burauTrace_eq_standard (q qi : K) (h : q * qi = 1) (w : BraidWord 3) :
    burauTrace (-q - qi) (generatorWeight q qi) w = standardBurauTrace (qi ^ 2) (q ^ 2) w := by
  have diagonal (j : Fin 3) :
      word3 (-q - qi) (generatorWeight q qi) w (supported j 1) j =
        burauWord (qi ^ 2) (q ^ 2) w (supported j 1) j := by
    have inverse : qi ^ j.val * q ^ j.val = 1 := by
      rw [← CommSemiring.mul_pow, CommSemiring.mul_comm qi q, h, Semiring.one_pow]
    apply diagonal_conj (fun k : Fin 3 => qi ^ k.val) (q ^ j.val) j inverse
    · exact word3_scale _ _ _ _ _
    · intro u k
      exact congrFun (word3_conj q qi h w u) k
  simp only [burauTrace, trace3, diagonal3, action3, standardBurauTrace, diagonal]

theorem pairedTrace_eq_folded (q qi : K) (h : q * qi = 1) (w : BraidWord 3) :
    pairedTrace (-q - qi) (generatorWeight q qi) w = foldedBurauTrace (qi ^ 2) (q ^ 2) w := by
  let scale : Pairing → K := fun j => if j = .parallel then 1 else qi
  have rescale (u : Column2 K) (j : Pairing) : scale2 qi u j = scale j * u j := by
    cases j <;> simp [scale2, scale, Semiring.one_mul]
  have diagonal (j : Pairing) :
      word2 (-q - qi) (generatorWeight q qi) w (supported j 1) j =
        foldedBurauWord (qi ^ 2) (q ^ 2) w (supported j 1) j := by
    let inv : K := if j = .parallel then 1 else q
    have inverse : scale j * inv = 1 := by
      cases j <;> simp [scale, inv, Semiring.one_mul, CommSemiring.mul_comm qi q, h]
    apply diagonal_conj scale inv j inverse
    · exact word2_scale _ _ _ _ _
    · intro u k
      have move := congrFun (word2_conj q qi h w u) k
      simp only [rescale] at move
      have basis : scale2 qi u = fun j => scale j * u j := funext (rescale u)
      rwa [basis] at move
  simp only [pairedTrace, trace2, diagonal2, action2, foldedBurauTrace, diagonal]

private theorem word3_mirror (d q qi : K) (w : BraidWord 3) (u : Column3 K) :
    word3 d (generatorWeight q qi) (w.map Crossing.mirror) u =
      word3 d (generatorWeight qi q) w u := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | mk index sign =>
      cases sign <;> simp only [List.map_cons,word3,Crossing.mirror,Sign.flip,generatorWeight,ih]

private theorem word2_mirror (d q qi : K) (w : BraidWord 3) (u : Column2 K) :
    word2 d (generatorWeight q qi) (w.map Crossing.mirror) u =
      word2 d (generatorWeight qi q) w u := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | mk index sign =>
      cases sign <;> simp only [List.map_cons,word2,Crossing.mirror,Sign.flip,generatorWeight,ih]

/-- Mirroring a four-strand word exchanges the two reciprocal Burau
parameters on both blocks, at parameters supplied as squares. -/
theorem burauTraces_mirror_squares (q qi : K) (h : q*qi = 1) (w : BraidWord 3) :
    standardBurauTrace (qi^2) (q^2) (w.map Crossing.mirror) = standardBurauTrace (q^2) (qi^2) w ∧
      foldedBurauTrace (qi^2) (q^2) (w.map Crossing.mirror) = foldedBurauTrace (q^2) (qi^2) w := by
  have inv : qi*q = 1 := (CommSemiring.mul_comm _ _).trans h
  have loop : -q-qi = -qi-q := by grind only
  constructor
  · rw [← burauTrace_eq_standard q qi h, ← burauTrace_eq_standard qi q inv]
    simp only [burauTrace,trace3,diagonal3,word3_mirror]
    rw [loop]
  · rw [← pairedTrace_eq_folded q qi h, ← pairedTrace_eq_folded qi q inv]
    simp only [pairedTrace,trace2,diagonal2,word2_mirror]
    rw [loop]

private def trivialWeight (d : K) : Matching → K
  | .through => d ^ 4 - 3 * d ^ 2 + 1
  | _ => 0

/-- The weighted trace with a specified initial boundary matching. -/
def weightedTrace (d : K) (weight : Sign → K) (m : Matching) (w : BraidWord 3) : K :=
  trivialWeight d m + (d ^ 2 - 1) * trace3 d weight m w + trace2 d weight m w

theorem weightedTrace_through (d : K) (weight : Sign → K) (w : BraidWord 3) :
    weightedTrace d weight .through w =
      (d ^ 4 - 3 * d ^ 2 + 1) + (d ^ 2 - 1) * burauTrace d weight w + pairedTrace d weight w :=
  rfl

theorem weightedTrace_nil (d : K) (weight : Sign → K) (m : Matching) :
    weightedTrace d weight m [] = d ^ closes m := by
  cases m with
  | through =>
    simp [weightedTrace, trivialWeight, trace3, trace2, diagonal3, diagonal2, word3, word2,
      action3, action2, supported, closes] <;> grind
  | oneCup p q =>
    rcases fin_three p with rfl | rfl | rfl <;> rcases fin_three q with rfl | rfl | rfl <;>
      simp [weightedTrace, trivialWeight, trace3, trace2, diagonal3, diagonal2, word3, word2,
        action3, action2, supported, pair3, pair2, complete, closes, disjoint] <;> grind
  | twoCups p q =>
    cases p <;> cases q <;>
      simp [weightedTrace, trivialWeight, trace3, trace2, diagonal3, diagonal2, word2,
        action3, action2, supported, pair2, closes] <;> grind

theorem weightedTrace_cons (d : K) (weight : Sign → K) (m : Matching) (c : Crossing 3)
    (w : BraidWord 3) :
    weightedTrace d weight m (c :: w) =
      let step := appendCup m c.index
      weightedTrace d weight m w + weight c.sign * d ^ step.1 * weightedTrace d weight step.2 w := by
  have trivial : trivialWeight d (appendCup m c.index).2 = 0 := by
    cases m with
    | through => rfl
    | oneCup p q =>
      simp only [appendCup]
      split
      · rfl
      · split <;> rfl
    | twoCups p q => rfl
  simp only [weightedTrace, trace3, trace2, diagonal3, diagonal2, word3, word2,
    action3_linear, action2_linear, action3_cup, action2_cup, trivial]
  grind

end Jones.TL₄
