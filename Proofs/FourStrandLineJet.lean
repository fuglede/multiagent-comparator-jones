import Proofs.FourStrandLineAction

/-!
# Pairings of the indexed columns at y = exp(x+z), x² = z² = 0

The probe vanishes to first order. Only paths with at most two
insertions can affect the trace in the second jet ring.
-/

namespace Jones.TL₄.Line
open Lean.Grind MatrixTraceDerivatives MiddlePowers

abbrev T := Exchange.weight 1
abbrev Ti := Exchange.weight (-1)
theorem inv : T*Ti = 1 := by decide +kernel

/-- Zero constant, both first derivatives a, mixed derivative b. -/
def jet (a b : Int) : SecondJet := ⟨⟨0,a⟩,⟨a,b⟩⟩

theorem jet_add (a b c d : Int) : jet a b + jet c d = jet (a+c) (b+d) := rfl
theorem jet_mul (a b c d : Int) : jet a b * jet c d = jet 0 (2*a*c) := by
  change jet _ _ * jet _ _ =
    FirstJet.mk (FirstJet.mk 0 0) (FirstJet.mk 0 (2*a*c))
  change FirstJet.mk (FirstJet.mk (0*0 : Int) (0*c+a*0))
    (FirstJet.mk (0*c+a*0) (0*d+a*c+(a*c+b*0))) = _
  congr 1 <;> congr 1 <;> grind

theorem coeff_jet (l : Walk) (a b : Int) :
    coeff T Ti l * jet a b =
    jet (exponent l*a) (exponent l*b+exponent l*(exponent l-1)*a) := by
  generalize eq : coeff T Ti l = z
  have h := coeff_moments l
  change Exchange.moments (coeff T Ti l) _ _ at h
  rw [eq] at h
  rcases z with ⟨⟨v,x⟩,⟨y,z⟩⟩
  change v = _ ∧ 2*x = _ ∧ 2*y = _ at h
  change FirstJet.mk (FirstJet.mk (v*0) (v*a+x*0))
    (FirstJet.mk (v*a+y*0) (v*b+x*a+(y*a+z*0))) = _
  unfold jet
  congr 1 <;> congr 1 <;> grind

def pair (n : Int) : Int := 1-n*n
def basic (n : Int) := jet (pair n) (pair n)

private theorem recurrence {K : Type} [CommRing K] (t ti : K) (h : t*ti=1)
    (s : Sign) (z : Column3 K) :
    row t (burauWord t ti (step s) (burauWord t ti (step s) z)) =
    (1-t-ti)*(row t (burauWord t ti (step s) z) - row t z) +
      row t (burauWord t ti (step s.flip) z) := by
  cases s <;> simp [row, step, Sign.flip, burauWord, burauGenerator] <;> grind only

private theorem scale_three (a b : Int) :
    (1-T-Ti)*(basic a - basic b) =
    jet (3*(pair a-pair b)) (3*(pair a-pair b)) := by
  have h : 1-T-Ti = (⟨⟨3,0⟩,⟨0,2⟩⟩ : SecondJet) := by decide +kernel
  rw [h]
  unfold basic
  generalize pair a = x
  generalize pair b = y
  change FirstJet.mk (FirstJet.mk (3*(0-0) : Int) (3*(x-y)+0*(0-0)))
    (FirstJet.mk (3*(x-y)+0*(0-0)) (3*(x-y)+0*(x-y)+(0*(x-y)+2*(0-0)))) = _
  unfold jet
  congr 1 <;> congr 1 <;> grind

private theorem probe_values (i : Walk) :
    row T (col T Ti i) = basic (exponent i) ∧
    ∀ s, row T (burauWord T Ti (step s) (col T Ti i)) =
      basic (s.exponent+exponent i) := by
  induction i with
  | nil =>
    constructor
    · decide +kernel
    · intro s; cases s <;> decide +kernel
  | cons s i ih =>
    rw [show exponent (s::i) = s.exponent+exponent i from rfl]
    rw [show col T Ti (s::i) = burauWord T Ti (step s) (col T Ti i) from
      app T Ti (step s) (walk i) _]
    refine ⟨ih.2 s, ?_⟩
    intro k
    by_cases h : s = k.flip
    · subst s
      rw [undo T Ti inv, ih.1]
      cases k <;> simp [Sign.flip, Sign.exponent] <;> congr 1 <;> omega
    have eq : k = s := by cases s <;> cases k <;> simp_all [Sign.flip]
    subst k
    rw [recurrence T Ti inv, ih.1, ih.2, ih.2, scale_three]
    unfold basic
    rw [jet_add]
    cases s <;> simp only [Sign.exponent, Sign.flip, pair] <;> congr 1 <;> grind

theorem probe_col (i j : Walk) :
    probe T Ti i (col T Ti j) = basic (exponent j - exponent i) := by
  unfold probe col
  rw [← app, ← walk_add]
  have h : exponent (back i ++ j) = exponent j - exponent i := by
    have := exp_back i
    simp [exponent] at *
    omega
  rw [← h]
  exact (probe_values _).1

/-- Contributions of paths from i to j with one intermediate index. -/
def between (i j : Int) : List Power → Int
  | [] => 0
  | p::l => p.k * pair (p.i-i) * pair (j-p.i) + between i j l

theorem probe_body (i j : Walk) (l : List Power) :
    let a := pair (exponent j - exponent i)
    probe T Ti i (burauWord T Ti (body l) (col T Ti j)) =
      jet a (a + 2*between (exponent i) (exponent j) l) := by
  induction l generalizing i with
  | nil => simp only [body, burauWord, probe_col, basic, between, Int.mul_zero, Int.add_zero]
  | cons p l ih =>
    dsimp only at ih ⊢
    rw [body, app, rank_one T Ti inv, probe_lin, ih, ih, probe_col, coeff_jet]
    unfold basic
    rw [jet_mul, jet_add, between]
    unfold Power.i Power.k
    congr 1 <;> grind

def next (r : Bool) (i : Int) : Int := if r then 1-i else i+1

private theorem moved_exp (r : Bool) (i : Walk) :
    exponent (moved r i) = next r (exponent i) := by
  have negsum : exponent (i.map Sign.flip) = -exponent i := by
    induction i with
    | nil => rfl
    | cons s i ih =>
      rw [List.map_cons]
      change s.flip.exponent + exponent (i.map Sign.flip) = -(s.exponent + exponent i)
      cases s <;> simp only [Sign.flip, Sign.exponent] <;> omega
  cases r <;> simp [moved, next, exponent, Sign.exponent] at * <;> omega

def first (r : Bool) : List Power → Int
  | [] => 0
  | p::l => p.k * pair (next r p.i - p.i) + first r l

def second (r : Bool) : List Power → Int
  | [] => 0
  | p::l => p.k*p.k * pair (next r p.i - p.i) +
            2*p.k * between p.i (next r p.i) l + second r l

theorem trace_jet (r : Bool) (l : List Power) :
    standardBurauTrace T Ti (braid r l) =
    standardBurauTrace T Ti (tail r) + factor T r * jet (first r l) (second r l) := by
  induction l with
  | nil =>
    have h : jet 0 0 = 0 := rfl
    simp only [braid, body, List.nil_append, first, second, h, Semiring.mul_zero,
      Semiring.add_zero]
  | cons p l ih =>
    rw [show braid r (p::l) = part p ++ braid r l by
         simp only [braid, body, List.append_assoc], trace_step T Ti inv, ih]
    rw [braid, app, tail_col T Ti inv, scale, probe_scale, probe_body, moved_exp]
    rw [show ∀ x : SecondJet, coeff T Ti p.signs * (factor T r*x) =
        factor T r * (coeff T Ti p.signs*x) by intro x; grind only]
    rw [coeff_jet]
    rw [show ∀ a b c d : SecondJet, a + b*c + b*d = a + b*(d+c) by
          intro a b c d; grind only, jet_add, first, second]
    unfold Power.i Power.k
    congr 3 <;> grind

end Jones.TL₄.Line
