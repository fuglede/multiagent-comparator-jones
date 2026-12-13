import Proofs.FourStrandMiddlePowers

/-!
# Rank-one trace increments for the indexed parabolic generators

A signed list encodes the index i, and a second signed list the exponent k.
The syllable represents v^i a^k v^(-i), where v = b c a⁻¹ b⁻¹.
-/

namespace Jones.TL₄.Line
open Lean.Grind MiddlePowers

abbrev Walk := List Sign
structure Power where
  index : Walk
  signs : Walk

abbrev Power.i (p : Power) : Int := exponent p.index
abbrev Power.k (p : Power) : Int := exponent p.signs

def step : Sign → BraidWord 3
  | .positive => [⟨1,.positive⟩, ⟨2,.positive⟩, ⟨0,.negative⟩, ⟨1,.negative⟩]
  | .negative => [⟨1,.positive⟩, ⟨0,.positive⟩, ⟨2,.negative⟩, ⟨1,.negative⟩]

def walk : Walk → BraidWord 3
  | [] => []
  | s::l => step s ++ walk l

def back : Walk → Walk
  | [] => []
  | s::l => back l ++ [s.flip]

def tail : Bool → BraidWord 3
  | false => step .positive
  | true => [⟨1,.positive⟩, ⟨0,.positive⟩, ⟨2,.positive⟩,
             ⟨1,.positive⟩, ⟨0,.positive⟩, ⟨2,.positive⟩]

def part (p : Power) : BraidWord 3 :=
  walk p.index ++ (run 0 p.signs ++ walk (back p.index))

def body : List Power → BraidWord 3
  | [] => []
  | p::l => part p ++ body l

def braid (r : Bool) (l : List Power) : BraidWord 3 := body l ++ tail r

def total : List Power → Int
  | [] => 0
  | p::l => p.k + total l

theorem exp_back (i : Walk) : exponent (back i) = -exponent i := by
  induction i with
  | nil => rfl
  | cons s l ih =>
    rw [show exponent (s::l) = s.exponent+exponent l from rfl, back]
    unfold exponent at *
    cases s <;> simp [Sign.flip, Sign.exponent] <;> omega

theorem writhe_braid (r : Bool) (l : List Power) :
    writhe (braid r l) = total l + (if r then 6 else 0) := by
  have wa (a b : BraidWord 3) : writhe (a++b) = writhe a+writhe b := by simp [writhe]
  have ww (i : Walk) : writhe (walk i) = 0 := by
    induction i with
    | nil => rfl
    | cons s i ih => rw [walk, wa, ih]; cases s <;> decide +kernel
  have wp (p : Power) : writhe (part p) = p.k := by
    rw [part, wa, wa, ww, ww]
    simp [writhe, run, Power.k, exponent, List.map_map, Function.comp_def]
  have wb : writhe (body l) = total l := by
    induction l with
    | nil => rfl
    | cons p l ih => rw [body, total, wa, wp, ih]
  rw [braid, wa, wb]
  congr 1
  cases r <;> decide +kernel

variable {K : Type} [CommRing K] (t ti : K)
local notation "B" => burauWord t ti

theorem app (a b : BraidWord 3) (z : Column3 K) :
    B (a++b) z = B a (B b z) := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.cons_append, burauWord, ih, burauWord]

theorem walk_add (i j : Walk) : walk (i++j) = walk i ++ walk j := by
  induction i with
  | nil => rfl
  | cons s i ih => simp only [List.cons_append, walk, ih, List.append_assoc]

theorem lin (w : BraidWord 3) (a : K) (u v : Column3 K) :
    B w (fun i => a*u i+v i) = fun i => a*B w u i+B w v i := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [burauWord, ih]
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> cases c.sign <;>
      simp only [burauGenerator] <;> split <;> simp <;> grind

theorem scale (w : BraidWord 3) (a : K) (u : Column3 K) :
    B w (fun i => a*u i) = fun i => a*B w u i := by
  have h0 := lin t ti w 1 u (fun _ => 0)
  have h := lin t ti w a u (fun _ => 0)
  funext j
  have h0' := congrFun h0 j
  have h' := congrFun h j
  simp only [Semiring.one_mul, Semiring.add_zero] at h0' h'
  grind

def col (i : Walk) : Column3 K := B (walk i) (supported 0 1)
def row (x : Column3 K) : K := x 1-(1+t)*x 0
def probe (i : Walk) (x : Column3 K) := row t (B (walk (back i)) x)

theorem probe_lin (i : Walk) (a : K) (u v : Column3 K) :
    probe t ti i (fun j => a*u j+v j) = a*probe t ti i u + probe t ti i v := by
  simp only [probe, row, lin]
  grind only

theorem probe_scale (i : Walk) (a : K) (u : Column3 K) :
    probe t ti i (fun j => a*u j) = a*probe t ti i u := by
  simp only [probe, row, scale]
  grind only

variable (inv : t*ti = 1)
include inv

theorem undo (s : Sign) (z : Column3 K) : B (step s) (B (step s.flip) z) = z := by
  funext j
  cases s <;> rcases fin_three j with rfl|rfl|rfl <;>
    simp [step, Sign.flip, burauWord, burauGenerator] <;> grind only

theorem walk_back (i : Walk) (z : Column3 K) : B (walk i) (B (walk (back i)) z) = z := by
  induction i generalizing z with
  | nil => rfl
  | cons s l ih =>
    rw [back, walk_add, walk, app, app, ih, walk, walk, List.append_nil, undo t ti inv]

theorem rank_one (p : Power) (z : Column3 K) : B (part p) z =
    fun j => coeff t ti p.signs * probe t ti p.index z * col t ti p.index j + z j := by
  rw [part, app, standard_run t ti inv]
  have h (x : Column3 K) : row3 t (coeff t ti p.signs) 0 x =
      fun j => coeff t ti p.signs * row t x * supported 0 1 j + x j := by
    funext j
    rcases fin_three j with rfl|rfl|rfl <;> simp [row3, row, supported] <;> grind only
  rw [h, lin, walk_back t ti inv]
  rfl

omit inv in
private theorem expand (w : BraidWord 3) (i : Walk) (z : Column3 K) :
    probe t ti i (B w z) =
      z 0 * probe t ti i (B w (supported 0 1)) +
      z 1 * probe t ti i (B w (supported 1 1)) +
      z 2 * probe t ti i (B w (supported 2 1)) := by
  have eq : z = fun j => z 0 * supported 0 1 j +
      (z 1 * supported 1 1 j + z 2 * supported 2 1 j) := by
    funext j
    rcases fin_three j with rfl|rfl|rfl <;> simp [supported] <;> grind only
  conv => lhs; rw [eq]
  rw [lin, lin, scale, probe_lin, probe_lin, probe_scale]
  grind only

theorem trace_step (p : Power) (w : BraidWord 3) :
    standardBurauTrace t ti (part p ++ w) =
    standardBurauTrace t ti w + coeff t ti p.signs *
      probe t ti p.index (B w (col t ti p.index)) := by
  simp only [standardBurauTrace, app, rank_one t ti inv, expand t ti w p.index (col t ti p.index)]
  grind only

theorem fold_walk (i : Walk) (z : Column2 K) :
    foldedBurauWord t ti (walk i) z = z := by
  induction i with
  | nil => rfl
  | cons s i ih =>
    rw [walk]
    funext j
    cases s <;> cases j <;>
      simp [step, foldedBurauWord, ih, burauGenerator2, foldCrossing] <;> grind only

omit inv in
theorem fold_app (a b : BraidWord 3) (z : Column2 K) :
    foldedBurauWord t ti (a++b) z = foldedBurauWord t ti a (foldedBurauWord t ti b z) := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.cons_append, foldedBurauWord, ih, foldedBurauWord]

theorem fold_tail (r : Bool) (z : Column2 K) :
    foldedBurauWord t ti (tail r) z = fun i => (if r then t*t*t else 1) * z i := by
  funext j
  cases r <;> cases j <;>
    simp [tail, step, foldedBurauWord, foldCrossing, burauGenerator2] <;> grind only

theorem delta_step (s : Sign) (z : Column3 K) :
    B (tail true) (B (step s) z) = B (step s.flip) (B (tail true) z) := by
  funext j
  cases s <;> rcases fin_three j with rfl|rfl|rfl <;>
    simp [tail, step, Sign.flip, burauWord, burauGenerator] <;> grind only

def moved (r : Bool) (l : Walk) : Walk :=
  if r then l.map Sign.flip ++ [.positive] else .positive::l

def factor (t : K) (r : Bool) := if r then -(t*t) else 1

theorem tail_col (r : Bool) (i : Walk) :
    B (tail r) (col t ti i) = fun j => factor t r * col t ti (moved r i) j := by
  cases r with
  | false =>
    simp only [col, moved, factor, Bool.false_eq_true, ite_false, Semiring.one_mul,
      walk, app, tail]
  | true =>
    induction i with
    | nil =>
      funext j
      rcases fin_three j with rfl|rfl|rfl <;>
        simp [col, moved, factor, walk, step, tail, burauWord, burauGenerator, supported] <;>
        grind only
    | cons s i ih =>
      change B (tail true) (B (walk (s::i)) (supported 0 1)) =
        fun j => factor t true * B (walk (s.flip::moved true i)) (supported 0 1) j
      rw [walk, app, delta_step t ti inv]
      change B (step s.flip) (B (tail true) (col t ti i)) = _
      rw [ih, scale, walk, app]
      rfl

end Jones.TL₄.Line
