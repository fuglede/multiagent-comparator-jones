import Proofs.ConwayMultiplicity

/-!
Choose the framing that cancels the two denominator monomials.
A single exact specialization distinguishes all possible counts of
the positive hand at fixed length. No expansion at large n is run.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace FamilyPoly
open Laurent Examples

def frame : Bool → Int
  | false => -5
  | true => 5

def twistSum (b : Bool) : List Bool → Int
  | [] => frame b
  | c::cs => frame c + twistSum b cs

def writhe (b : Bool) (cs : List Bool) := twistSum b cs + frame false
def polynomialA (b : Bool) (cs : List Bool) :=
  jones (series b cs) partner (writhe b cs)
def phase2 (n : Int) : Rat := (parity n:Rat) * (2:Rat)^(3*n)

theorem phase2_add (n m : Int) : phase2 (n+m) = phase2 n * phase2 m := by
  have E : parity (n+m) = parity n * parity m := by
    unfold parity; split <;> split <;> split <;> omega
  unfold phase2
  rw [E,Int.mul_add,Rat.zpow_add (by decide +kernel : (2:Rat) ≠ 0)]
  grind

theorem phase2_one (b : Bool) : phase2 (frame b) = beta b 2 := by cases b <;> decide +kernel

theorem phase2_many (b : Bool) (cs : List Bool) : phase2 (twistSum b cs) = phases b 2 cs := by
  induction cs with
  | nil => exact phase2_one b
  | cons c cs i => rw [twistSum,phases,phase2_add,phase2_one,i]

theorem normalized (b : Bool) (cs : List Bool) :
    let s2 := -(delta 2)^2
    s2*ev (polynomialA b cs) 2 = s2-(1+s2)*(1-factor false 2)*(1-factors b 2 cs) := by
  have e := polynomial (a:=2) (by decide +kernel) b cs
  have p := phase2_add (-(writhe b cs)) (writhe b cs)
  have f : phase2 (writhe b cs) = phases b 2 cs * beta false 2 := by
    rw [writhe,phase2_add,phase2_one,phase2_many]
  rw [show -writhe b cs+writhe b cs=0 by omega,show phase2 0 = 1 by decide +kernel,f] at p
  have g : ev (polynomialA b cs) 2 =
      phase2 (-(writhe b cs))*ev (closed (series b cs) partner) 2 := by
    rw [polynomialA,jones,ev_times (by decide +kernel)]
    have t : parity (-(writhe b cs)) = parity (writhe b cs) := by
      unfold parity; split <;> split <;> omega
    rw [phase2,t,show -3*writhe b cs=3*(-writhe b cs) by omega]
    rfl
  dsimp only at e ⊢
  rw [g,← Rat.mul_assoc, Rat.mul_comm _ (phase2 _),Rat.mul_assoc,e,← Rat.mul_assoc,← p]
  grind

theorem recover {b c : Bool} {xs ys : List Bool}
    (h : ∀ i, coeff (polynomialA b xs) i = coeff (polynomialA c ys) i) :
    factors b 2 xs = factors c 2 ys := by
  have r := normalized b xs
  have t := normalized c ys
  rw [ev_eq (a:=2) (by decide +kernel) h] at r
  have u : (1 + -(delta 2)^2)*(1-factor false 2) ≠ 0 := by decide +kernel
  dsimp only at r t
  have K := Rat.mul_eq_zero.mp
    (show (1 + -(delta 2)^2)*(1-factor false 2)*(factors b 2 xs - factors c 2 ys) = 0 by grind)
  have := K.resolve_left u
  grind

def copies (n : Nat) (b : Bool) := List.replicate n b

theorem product_count (b : Bool) (cs : List Bool) (n : Nat) (c : Bool) :
    factors b 2 (copies n c ++ cs) = (factor c 2)^n * factors b 2 cs := by
  induction n with
  | zero => simp [copies]
  | succ n i =>
    unfold copies at *
    rw [List.replicate_succ,List.cons_append,factors,i,Rat.pow_succ]
    grind

def lastHand (p : Nat) : Bool := if p = 0 then true else false
def hands (n p : Nat) :=
  if p = 0 then copies (n-1) true else copies (p-1) false ++ copies (n-p) true
def measure (n p : Nat) := (factors (lastHand p) 2 (hands n p))^2

theorem factors_eq (n p : Nat) (h : 0 < n) :
    factors (lastHand p) 2 (hands n p) = (factor false 2)^p * (factor true 2)^(n-p) := by
  by_cases g : p = 0
  · subst p
    have e := product_count true [] (n-1) true
    rw [List.append_nil,factors] at e
    simp [hands,lastHand,e]
    conv => rhs; rw [show n=n-1+1 by omega,Rat.pow_succ]
  · have e := product_count false [] (n-p) true
    rw [List.append_nil,factors] at e
    simp only [hands,lastHand,ite_eq_right g,product_count,e]
    rw [show (factor false 2)^p = (factor false 2)^(p-1) * factor false 2 by
      conv => lhs; rw [show p=p-1+1 by omega,Rat.pow_succ]]
    grind

theorem measure_eq (n p : Nat) (h : 0 < n) :
    measure n p = ((factor false 2)^2)^p * ((factor true 2)^2)^(n-p) := by
  have sq (x : Rat) (k : Nat) : (x^k)^2 = (x^2)^k := by
    induction k with
    | zero => simp; grind
    | succ k i => rw [Rat.pow_succ x,Rat.pow_succ (x^2)]; grind
  rw [measure,factors_eq _ _ h,← sq,← sq]
  grind

theorem increasing {n p : Nat} (h : p < n) : measure n p < measure n (p+1) := by
  let a := (factor false 2)^2
  let b := (factor true 2)^2
  have g : 0 < b := by decide +kernel
  have j : 0 < a := by decide +kernel
  have r : b < a := by decide +kernel
  have v := Rat.mul_lt_mul_of_pos_right (Rat.mul_lt_mul_of_pos_left r (Rat.pow_pos (n:=p) j)) (Rat.pow_pos (n:=n-(p+1)) g)
  rw [measure_eq _ _ (by omega),measure_eq _ _ (by omega)]
  change a^p * b^(n-p) < a^(p+1) * b^(n-(p+1))
  rw [show n-p=n-(p+1)+1 by omega,Rat.pow_succ b,Rat.pow_succ a]
  grind

theorem strict {n p q : Nat} (h : p < q) (e : q ≤ n) : measure n p < measure n q := by
  induction q with
  | zero => omega
  | succ q i =>
    have u := increasing (n:=n) (p:=q) (by omega)
    by_cases v : p = q
    · rwa [v]
    have := i (by omega) (by omega)
    grind

theorem distinct {n p q : Nat} (u : p ≤ n) (v : q ≤ n)
    (h : ∀ i, coeff (polynomialA (lastHand p) (hands n p)) i = coeff (polynomialA (lastHand q) (hands n q)) i) :
    p = q := by
  have eq : measure n p = measure n q := by unfold measure; rw [recover h]
  by_cases t : p < q
  · have := strict t v; grind
  by_cases s : q < p
  · have := strict s u; grind
  omega

end FamilyPoly
end Jones.Arborescent.Raw
