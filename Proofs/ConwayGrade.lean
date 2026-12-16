import Proofs.ConwayDistinct

/-!
Record the grade and framing shift explicitly, so the common jet
in the family is obtained in t and includes its sign and derivative.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace FamilyPoly
open Laurent Examples

def grade : Expr → Int
  | .flat => 0
  | .turn d => grade d + 2
  | .down d => -1 + grade d
  | .back d => 1 + grade d
  | .sum x y => grade x + grade y

def exponent : Expr → Int
  | .flat => 0
  | .turn d => exponent d
  | .down d => 1 + exponent d
  | .back d => -1 + exponent d
  | .sum x y => exponent x + exponent y

def Track (p : Pairing) (x : C) (r d : Int) :=
  Laurent.Good p.1 r d x.a ∧ Laurent.Good p.2 (r+2) d x.b

theorem Track.sum {p q : Pairing} {x y : C} {r s d e : Int}
    (h : Track p x r d) (k : Track q y s e) : Track (compose p q) (join x y) (r+s) (d+e) := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,f⟩ := k
  have t := a.prod f
  have w := b.prod c
  have u := loop_rule.prod (b.prod f)
  rw [show r+(s+2)=r+s+2 by omega] at t
  rw [show r+2+s=r+s+2 by omega] at w
  rw [show -2+(r+2+(s+2))=r+s+2 by omega,Int.zero_add] at u
  have eq (z : J) : mul ⟨0,1,0⟩ z = shift z := by
    apply eqJ <;> simp only [mul,shift] <;> grind
  rw [eq] at u
  exact ⟨a.prod c,(t.plus w).plus u⟩

theorem track (x : Expr) : Track (bracket x) x.col (grade x) (exponent x) := by
  induction x with
  | flat =>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    all_goals first | (apply eqJ <;> decide +kernel) | (simp [Support,bracket,grade] <;> decide)
  | turn x i =>
    refine ⟨i.2,?_⟩
    rw [grade,show grade x+2+2=grade x+4 by omega]
    exact i.1.flip
  | down x i =>
    have p : Track positive (D H) (-1) 1 := by
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      all_goals first | (apply eqJ <;> decide +kernel) | (simp [Support,positive] <;> decide)
    have t := p.sum i
    rw [add_D,addH] at t
    exact t
  | back x i =>
    have p : Track negative (B H) 1 (-1) := by
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      all_goals first | (apply eqJ <;> decide +kernel) | (simp [Support,negative] <;> decide)
    have t := p.sum i
    rw [add_B,addH] at t
    exact t
  | sum _ _ i j => exact i.sum j

theorem close_track (x y : Expr) :
    Laurent.Good (closed x y) (grade x+grade y+2) (exponent x+exponent y) (pair x.col y.col) := by
  obtain ⟨a,b⟩ := (track x).sum (track y)
  have f := loop_rule.flip.prod a
  rw [show -2+4+(grade x+grade y)=grade x+grade y+2 by omega,Int.zero_add] at f
  have eq (z : J) : mul (neg ⟨0,1,0⟩) z = neg (shift z) := by
    apply eqJ <;> simp only [mul,shift,neg] <;> grind
  rw [eq] at f
  exact b.plus f

def offset (b : Bool) (cs : List Bool) :=
  3*writhe b cs - (grade (series b cs)+grade partner+2)

theorem residue (b : Bool) (cs : List Bool) :
    offset b cs % 8 = 4*(writhe b cs % 2) := by
  have k : grade partner = 27 := by decide
  unfold offset writhe
  induction cs with
  | nil => cases b <;> decide
  | cons c cs i =>
    rw [series,grade,twistSum]
    cases c
    · rw [show grade (hand false) = 21 by decide,show frame false = -5 by decide] at *
      omega
    · rw [show grade (hand true) = 3 by decide,show frame true = 5 by decide]
      omega

theorem represent (b : Bool) (cs : List Bool) :
    Represents (series b cs) partner (writhe b cs) (readT (polynomialA b cs)) := by
  have E := residue b cs
  unfold offset at E
  have t := close_track (series b cs) partner
  intro n
  unfold polynomialA jones
  rw [read_back _ (framed _ _ (writhe b cs) _ t.ok (by omega))]

theorem hand_jet (b : Bool) : 4*(hand b).col.a.l =
    ((3*frame b - exponent (hand b):Int):Rat) := by
  cases b <;> decide +kernel

theorem series_jet (b : Bool) (cs : List Bool) : 4*(series b cs).col.a.l =
    ((3*twistSum b cs - exponent (series b cs):Int):Rat) := by
  induction cs with
  | nil => exact hand_jet b
  | cons c cs i =>
    have L : (hand c).col.a.c = 1 := (Examples.single c).atH.1
    have R : (series b cs).col.a.c = 1 := (Examples.good b cs).atH.1
    have := hand_jet c
    rw [series,exponent,twistSum,Expr.col]
    simp only [join,mul,L,R]; grind

theorem pair_jet (b : Bool) (cs : List Bool) :
    let x := series b cs
    (pair x.col partner.col).c = 1 ∧
    4*(pair x.col partner.col).l = ((3*writhe b cs - (exponent x+exponent partner):Int):Rat) := by
  have p := Examples.good b cs
  have X : (series b cs).col.a.c = 1 := p.atH.1
  have Y : (series b cs).col.b.c = 0 := p.atH.2
  have Z : partner.col.a.c = 0 := partner_match.1
  have T : partner.col.b.c = 1 := partner_match.2
  have E : 4*partner.col.b.l = ((3*frame false - exponent partner:Int):Rat) := by decide +kernel
  have F := series_jet b cs
  simp only [pair,join,mul,add,shift,neg,X,Y,Z,T,writhe]
  grind

end FamilyPoly
end Jones.Arborescent.Raw
