import Proofs.IntegerLaurentRing

/-!
# Laurent coefficients measured from an upper degree bound

For coefficients at the top few degrees the product law is an ordinary
one-sided convolution. This gives a finite calculation even when the
Laurent factors have nonzero terms many degrees below the bound.
-/

namespace Jones.SparseLaurent

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- Convolution of coefficients indexed by distance below an upper bound. -/
def upperConvolution (left right : Nat → Int) : Nat → Int
  | 0 => left 0*right 0
  | n+1 => left 0*right (n+1)+upperConvolution (fun k => left (k+1)) right n

/-- The coefficient at offset `n` uses only input offsets up to `n`. -/
theorem upperConvolution_congr_below (left right left' right' : Nat → Int) (n : Nat)
    (hl : ∀ j ≤ n, left j = left' j) (hr : ∀ j ≤ n, right j = right' j) :
    upperConvolution left right n = upperConvolution left' right' n := by
  induction n generalizing left right left' right' with
  | zero => rw [upperConvolution,upperConvolution,hl 0 (by omega),hr 0 (by omega)]
  | succ n ih =>
    rw [upperConvolution,upperConvolution,hl 0 (by omega),hr (n+1) (by omega)]
    congr 1
    exact ih _ _ _ _ (fun j le => hl (j+1) (by omega)) (fun j le => hr j (by omega))

/-- A Laurent monomial translates each coefficient of its other factor. -/
theorem laurentCoefficient_monomial_mul (d : Int) (p : Laurent) (e : Int) :
    laurentCoefficient (monomial d*p) e = laurentCoefficient p (e-d) := by
  obtain ⟨words,hw⟩ := p.property
  have pEq : p = ofPolynomial words := ext_value fun t => congrFun hw t
  have shifted : monomial d*ofPolynomial words = ofPolynomial (addShift [] words d 1) := by
    apply ext_value
    intro t
    rw [mul_value,monomial_value]
    change t.val^d*evaluate t.val words = evaluate t.val (addShift [] words d 1)
    rw [evaluate_addShift _ t.property]
    simp [evaluate,Rat.mul_comm,Rat.zero_add]
  rw [pEq,shifted,laurentCoefficient_ofPolynomial,laurentCoefficient_ofPolynomial,coefficient_addShift]
  simp [coefficient]

private theorem laurentCoefficient_monomial (d e : Int) :
    laurentCoefficient (monomial d) e = if e=d then 1 else 0 := by
  rw [monomial,laurentCoefficient_ofPolynomial]
  simp [coefficient]

private theorem trim_coefficient (p : Laurent) (a e : Int) :
    laurentCoefficient (p-(Int.cast (laurentCoefficient p a):Laurent)*monomial a) e =
      laurentCoefficient p e - laurentCoefficient p a*(if e=a then 1 else 0) := by
  rw [Ring.sub_eq_add_neg,laurentCoefficient_add,laurentCoefficient_neg,laurentCoefficient_int_mul,
    laurentCoefficient_monomial]
  omega

private theorem trim_bound {p : Laurent} {a : Int} (hp : DegreeLE p a) :
    DegreeLE (p-(Int.cast (laurentCoefficient p a):Laurent)*monomial a) (a-1) := by
  intro e he
  rw [trim_coefficient]
  by_cases same : e=a
  · simp [same]
  · simp [same,hp e (by omega)]

/-- At offset `k` below the sum of two degree bounds, only the first
`k+1` coefficients of either factor contribute. -/
theorem laurentCoefficient_mul_upper {p q : Laurent} {a b : Int}
    (hp : DegreeLE p a) (hq : DegreeLE q b) (k : Nat) :
    laurentCoefficient (p*q) (a+b-(k:Int)) =
      upperConvolution (fun j => laurentCoefficient p (a-(j:Int))) (fun j => laurentCoefficient q (b-(j:Int))) k := by
  induction k generalizing p a with
  | zero =>
    simpa [upperConvolution] using laurentCoefficient_mul_at_or_above hp hq (Int.le_refl (a+b))
  | succ n ih =>
    let head : Laurent := (Int.cast (laurentCoefficient p a):Laurent)*monomial a
    let tail := p-head
    let point := a+b-((n+1:Nat):Int)
    have expanded : p*q = head*q+tail*q := by dsimp [tail]; grind only
    have tailBound : DegreeLE tail (a-1) := trim_bound hp
    have pointTail : point = (a-1)+b-(n:Int) := by omega
    have pointHead : point-a = b-((n+1:Nat):Int) := by omega
    have tailEq : (fun j : Nat => laurentCoefficient tail ((a-1)-(j:Int))) =
        fun j : Nat => laurentCoefficient p (a-((j+1:Nat):Int)) := by
      funext j
      change laurentCoefficient (p-(Int.cast (laurentCoefficient p a):Laurent)*monomial a) (a-1-(j:Int)) = _
      rw [trim_coefficient,ite_eq_right (by omega),Int.mul_zero,Int.sub_zero]
      congr 1
      omega
    change laurentCoefficient (p*q) point = _
    rw [expanded,laurentCoefficient_add,show head*q = (Int.cast (laurentCoefficient p a):Laurent)*(monomial a*q)
      from Semiring.mul_assoc _ _ _,laurentCoefficient_int_mul,laurentCoefficient_monomial_mul,pointHead]
    have tailCoeff := ih tailBound
    rw [← pointTail,tailEq] at tailCoeff
    rw [tailCoeff,upperConvolution]
    simp

end Jones.SparseLaurent
