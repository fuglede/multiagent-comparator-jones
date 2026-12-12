import Proofs.FourStrandCubeMatrices

/-!
Specialize the two-run trace and its logarithmic derivative at y = ω,
where t = -y. A scalar three-strand matrix makes the trace slope
computable from the determinant, without differentiating either piece.
-/

namespace Jones.TL₄.CubeRoot

open Lean.Grind Exchange MatrixTraceDerivatives
open MiddlePowers (coeff)
attribute [local instance] Lean.Grind.Ring.intCast
local notation "expRun" => MiddlePowers.exponent

abbrev J := FirstJet E

def phase (a : Int) : E :=
  if a % 3 = 0 then 1 else if a % 3 = 1 then ⟨0,1⟩ else ⟨-1,-1⟩

private theorem phase_add (a b : Int) : phase (a+b) = phase a * phase b := by
  unfold phase
  split <;> split <;> repeat' first | split | omega | decide +kernel

/-- Value and logarithmic derivative of y^a. -/
def ypow (a : Int) : J := ⟨phase a, (Int.cast a : E) * phase a⟩

theorem ypow_add (a b : Int) : ypow (a+b) = ypow a * ypow b := by
  unfold ypow
  rw [phase_add, Ring.intCast_add]
  change FirstJet.mk _ _ =
    FirstJet.mk (phase a*phase b)
      (phase a*(Int.cast b*phase b)+Int.cast a*phase a*phase b)
  congr 1
  grind only

def monomial (a : Int) : J := if a % 2 = 0 then ypow a else -ypow a

theorem monomial_add (a b : Int) : monomial (a+b) = monomial a * monomial b := by
  unfold monomial
  rw [ypow_add]
  split <;> split <;> split <;> first | omega | grind only

abbrev T : J := monomial 1
abbrev Ti : J := monomial (-1)

theorem inv : T*Ti = 1 := by decide +kernel

theorem run_power (l : List Sign) :
    (1+T)*coeff T Ti l = 1-ypow (expRun l) := by
  induction l with
  | nil => decide +kernel
  | cons s l ih =>
    rw [show expRun (s::l) = s.exponent+expRun l from rfl, ypow_add]
    have a : ypow 1 = -T := by decide +kernel
    have b : ypow (-1) = -Ti := by decide +kernel
    have i := inv
    cases s <;> simp only [coeff, Sign.exponent, a, b] <;> grind only

theorem block_det (w : BraidWord 2) :
    let a := block T Ti w
    a.a*a.d-a.b*a.c = ypow (exponent w) := by
  induction w with
  | nil => decide +kernel
  | cons l w ih =>
    obtain ⟨i,s⟩ := l
    dsimp only at ih
    rw [show exponent (⟨i,s⟩::w) = s.exponent+exponent w from rfl, ypow_add]
    have a : ypow 1 = -T := by decide +kernel
    have b : ypow (-1) = -Ti := by decide +kernel
    by_cases h : i.val = 0 <;> cases s <;>
      simp only [block, step, h, ite_true, ite_false, Sign.exponent, a, b] <;> grind only

theorem val_mul (x y : J) : (x*y).value = x.value*y.value := rfl
theorem val_sub (x y : J) : (x-y).value = x.value-y.value := rfl
theorem val_neg (x : J) : (-x).value = -x.value := rfl
theorem val_T : T.value = t := rfl
theorem val_Ti : Ti.value = ti := by decide +kernel
theorem val_one : (1 : J).value = 1 := rfl

theorem block_value (w : BraidWord 2) :
    let a := block T Ti w
    let b := block t ti w
    a.a.value = b.a ∧ a.b.value = b.b ∧ a.c.value = b.c ∧ a.d.value = b.d := by
  induction w with
  | nil => decide +kernel
  | cons l w ih =>
    obtain ⟨i,s⟩ := l
    obtain ⟨a,b,c,d⟩ := ih
    by_cases h : i.val = 0 <;> cases s <;>
      simp only [block, step, h, ite_true, ite_false, val_mul, val_sub, val_neg,
        jetValue_add, val_T, val_Ti, a,b,c,d, and_self]

theorem pairing_value (g h : BraidWord 2) :
    (pairing T Ti (block T Ti g) (block T Ti h)).value =
    pairing t ti (block t ti g) (block t ti h) := by
  obtain ⟨a,_,c,d⟩ := block_value g
  obtain ⟨a',_,c',d'⟩ := block_value h
  simp only [pairing, Block.first, Block.trace, jetValue_add, val_mul, val_sub, val_T,
    val_Ti, val_one, a,c,d,a',c',d', show (2 : J).value = 2 from rfl]

theorem scalar_slope (g h : BraidWord 2) (e : Int)
    (w : exponent (g ++ h) = e) (ep : e % 3 = 0)
    (tr : (block T Ti (g ++ h)).trace.value = -2) :
    (block T Ti (g ++ h)).trace.slope = -(Int.cast e : E) ∧
    Allowed (pairing T Ti (block T Ti g) (block T Ti h)).value := by
  obtain ⟨a,b,c,d⟩ := block_value (g ++ h)
  simp only [Block.trace, jetValue_add, a, d] at tr
  obtain ⟨⟨aa,bb,cc,dd⟩,ok⟩ := scalar g h tr
  rw [pairing_value]
  refine ⟨?_,ok⟩
  have det := block_det (g ++ h)
  dsimp only at det
  have slope := congrArg FirstJet.slope det
  simp only [jetSlope_sub, jetSlope_mul, a,b,c,d,aa,bb,cc,dd,w,ypow,phase,ep,ite_true] at slope
  simp only [Block.trace,jetSlope_add]
  grind only

private theorem clear_sums (f r d u x y p z a b : J)
    (ht : f*z = f*(r+2-d*(x+y))*u + T*x*y*p)
    (hx : d*x = 1-a) (hy : d*y = 1-b) :
    f*d*d*(r+a+b)*u + T*(1-a)*(1-b)*p = f*d*d*z := by
  have eq := congrArg (fun v => d*d*v) ht
  have ha : a = 1-d*x := by grind only
  have hb : b = 1-d*y := by grind only
  rw [ha,hb]
  grind only

/-- Both geometric sums are cleared simultaneously. -/
theorem cleared (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,EndPowers.word g h m n⟩)
    (unit : jonesCoefficient ⟨3,EndPowers.word g h m n⟩ = oneCoefficient)
    (w : writhe (EndPowers.word g h m n) = -5) :
    let s := T+Ti
    let f := (1+T+T*T)*(1+T)*(1+T)
    let p := pairing T Ti (block T Ti g) (block T Ti h)
    let u := (block T Ti (g ++ h)).trace
    f*(s+ypow (expRun m)+ypow (expRun n))*(s+u) +
      T*(1-ypow (expRun m))*(1-ypow (expRun n))*p = f*((1+T)*monomial 2) := by
  have eq := unit_trace monomial (by decide +kernel) monomial_add _ knot unit
  dsimp only at eq
  rw [w,show (-((-5+1)/2) : Int) = 2 by decide] at eq
  have ht := EndPowers.trace_factor T Ti inv g h m n
  dsimp only [EndPowers.interpolate] at ht
  rw [eq] at ht
  exact clear_sums (1+T+T*T) (T+Ti) (1+T) _ _ _ _ _ _ _ ht (run_power m) (run_power n)

end Jones.TL₄.CubeRoot
