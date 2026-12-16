import Proofs.ConwaySurgery
import Proofs.ConwayTriple

/-!
# The exceptional row (2,3,|6n+1|) from explicit bracket words

This calculation does not use either of the special values of curvature
as an input. All coefficients are extracted from the same two boxes.
-/
namespace Jones.Arborescent.Exceptional
open Lean.Grind Jones.TL₂.SecondOrder

def inverseTwist (x : Col Rat) : Col Rat :=
  ⟨mul ⟨1,1/2,1/8⟩ x.a, add (neg x.a) (mul ⟨1,-1/2,1/8⟩ x.b)⟩

theorem inverse (x : Col Rat) :
    twist (1/2) (1/8) (inverseTwist x) = x ∧
    inverseTwist (twist (1/2) (1/8) x) = x := by
  cases x with
  | mk a b =>
    cases a; cases b
    simp only [twist,inverseTwist,mul,add,neg,Col.mk.injEq,Jet.mk.injEq]
    grind

def back : Nat → Col Rat → Col Rat
  | 0, x => x
  | k+1, x => inverseTwist (back k x)

def minus (x : Col Rat) : Col Rat := ⟨neg x.a, neg x.b⟩

def left := rotate (twist (1/2) (1/8) (twist (1/2) (1/8) (horizontal : Col Rat)))
def right := minus (rotate (back 3 horizontal))
def base := minus (back 6 (rotate (join left right)))

theorem coefficients :
    left.a.c = 2 ∧ left.b.c = -1 ∧ right.a.c = 3 ∧ right.b.c = 1 ∧
    base.a.c = 1 ∧ base.b.c = 0 ∧ (f base + 1)/2 = 12 ∧
    base.a.l^2 - 2*(base.a.q+12) = 0 ∧ 2*(base.a.l*12-base.b.q) = -84 := by
  decide +kernel

/-- After transferring ST^(-6) the filling is at -n. The coefficient r
of order two in the exponential quotient cancels identically. -/
theorem polynomial (n r : Rat) :
    kappa (Surgery.ratio base (-n) r) = 132*n^2+84*n := by
  obtain ⟨_,_,_,_,a,b,m,d,e⟩ := coefficients
  have g := (Surgery.filling base a b (-n) r).2.2
  rw [m,d,e] at g
  grind

theorem cap (n l k : Int) (r : Rat) (hn : n ≠ 0)
    (level : 576*l = (2^2-1)*(3^2-1)*((6*n+1)^2-1))
    (h : (k:Rat) = kappa (Surgery.ratio base (-(n:Rat)) r)) :
    Triple.Cap l k := by
  rw [polynomial] at h
  have p : k = 132*n^2+84*n := by
    apply Rat.intCast_inj.mp
    simpa using h
  exact .family n 84 0 hn level (by decide) (by decide) (by omega)

end Jones.Arborescent.Exceptional
