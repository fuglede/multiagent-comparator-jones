import Proofs.ConwayGrade

/-!
An arbitrary number of summands. The jets and the separating test
start from the same lists of coefficients in t. Primeness is a
topological assertion and is not part of this theorem.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace FamilyPoly
open Laurent Examples

open Tree Assembly

theorem first_two (b : Bool) (cs : List Bool) :
    let v := readT (polynomialA b cs)
    value v = 1 ∧ firstMoment v = 0 := by
  let x := series b cs
  let r := grade x + grade partner + 2
  let d := exponent x + exponent partner
  let w := writhe b cs
  let v := readT (polynomialA b cs)
  have h : Represents x partner w v := represent b cs
  have E : (3*w-r)%8 = 4*(w%2) := residue b cs
  have S : parity w * Laurent.sign (3*w-r) = 1 := by
    unfold parity Laurent.sign
    split <;> split <;> omega
  have c := h.moment r d (fun _ => 1)
  have l := h.moment r d id
  rw [S] at c l
  simp only [Int.one_mul,Int.mul_one] at c
  simp only [id,Int.one_mul,Laurent.linear] at l
  change _ = value v at c
  have t : jet (norm r d (closed x partner)) = pair x.col partner.col :=
    (close_track _ _).value
  have a : (pair x.col partner.col).c = 1 ∧
      4*(pair x.col partner.col).l = ((3*w-d:Int):Rat) := pair_jet b cs
  rw [← t,moments,c,l] at a
  have j : value v = 1 := Rat.intCast_inj.mp (a.1.trans
    (show (1:Rat) = ((1:Int):Rat) by decide +kernel))
  refine ⟨j,?_⟩
  rw [j] at a
  have m : (firstMoment v:Rat) = ((0:Int):Rat) := by dsimp only at a; grind
  exact Rat.intCast_inj.mp m

theorem jet_all (b : Bool) (cs : List Bool) :
    let v := readT (polynomialA b cs)
    value v = 1 ∧ firstMoment v = 0 ∧ secondMoment v = -288*((cs.length:Int)+1) := by
  obtain ⟨a,g⟩ := first_two b cs
  have e := (represent b cs).invariants.2.symm.trans (Examples.good b cs).paired.2
  have k : curvature (readT (polynomialA b cs)) = 288*((cs.length:Int)+1) :=
    Rat.intCast_inj.mp (by simpa using e)
  rw [curvature,a,g] at k
  exact ⟨a,g,by omega⟩

def listT (n p : Nat) := readT (polynomialA (lastHand p) (hands n p))
def input (n p : Nat) := series (lastHand p) (hands n p)

theorem count {n p : Nat} (a : 0 < n) (b : p ≤ n) : (hands n p).length+1 = n := by
  unfold hands
  split <;> simp [copies] <;> omega

theorem different {n p q : Nat} (a : p ≤ n) (b : q ≤ n)
    (h : ∀ i, coeff (listT n p) i = coeff (listT n q) i) : p = q := by
  apply distinct a b
  intro i
  have e (v : Poly) : coeff (substitute v) i =
      weight v (fun j => if -4*j = i then 1 else 0) := by
    unfold coeff
    induction v with
    | nil => rfl
    | cons t v j => obtain ⟨_,_⟩ := t; rw [substitute,weight,weight,j]
  have u := represent (lastHand p) (hands n p) i
  have v := represent (lastHand q) (hands n q) i
  unfold polynomialA
  rw [u,v,e,e]
  exact ext_weight h _

theorem multiplicity (n : Nat) (h : 0 < n) (ρ : Marks) :
    (∀ p : Fin (n+1), let v := listT n p
      value v = 1 ∧ firstMoment v = 0 ∧ secondMoment v = -288*(n:Int) ∧
      Represents (input n p) partner (writhe (lastHand p) (hands n p)) v ∧
      (input n p).cost + partner.cost = 11*(n+1) ∧
      ∃ b, ∃ d : Picture b, Trace ρ (input n p) partner d ∧ LMO.connected b = (n:Rat) ∧
        b.score.curvature = 288*(n:Int)) ∧
    (∀ p q : Fin (n+1), (∀ i, coeff (listT n p) i = coeff (listT n q) i) → p = q) := by
  constructor
  · intro p
    have e := count (p:=p.val) h (by omega)
    have j := Examples.good (lastHand p) (hands n p)
    have f := j.length
    have g := end_data.2.2.2.2.2
    obtain ⟨a,b,c⟩ := jet_all (lastHand p) (hands n p)
    obtain ⟨z,d,t,m,k,_⟩ := j.upper ρ
    refine ⟨a,b,by unfold listT; omega,represent _ _,?_,z,d,t,?_,by omega⟩
    · unfold input; omega
    · rw [m,show ((hands n p).length:Int)+1=(n:Int) by omega]
      exact Rat.intCast_natCast n
  · intro p q e
    exact Fin.ext (different (by omega) (by omega) e)

end FamilyPoly
end Jones.Arborescent.Raw
