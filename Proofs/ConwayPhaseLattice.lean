import Proofs.ConwayOrbit

/-!
Second-order integrality, with an arbitrary choice of common phase.
The second coordinate has the other half-period. Thus a normalized
closed curvature is an integer without supplying a Taylor coefficient.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

def Integral (z : J) (d : Rat) : Prop :=
  ∃ q m k : Int, z.c = q ∧ z.l = m+d*q ∧ 2*z.q = k+2*d*m+d^2*q

def Lattice (x : C) : Prop := ∃ d : Rat, Integral x.a d ∧ Integral x.b (d+1/2)
def At (x : C) (a : V) := x.a.c = a.q ∧ x.b.c = a.p
def Det (x y : C) := (pair x y).c = 1 ∨ (pair x y).c = -1

variable {x y : C} {a b : V} {s t : J} {d e : Rat}

theorem Integral.offset (h : Integral s d) (n : Int) : Integral s (d+n) := by
  obtain ⟨q,m,k,r,u,v⟩ := h
  exact ⟨q,m-n*q,k-2*n*m+n^2*q,r,by grind,by grind⟩

theorem Integral.times (h : Integral s d) (i : Integral t e) : Integral (mul s t) (d+e) := by
  obtain ⟨q,m,k,r,u,v⟩ := h
  obtain ⟨p,n,j,a,b,c⟩ := i
  refine ⟨q*p,q*n+m*p,q*j+2*m*n+k*p,?_,?_,?_⟩ <;> simp only [mul] <;> grind

theorem Integral.plus (h : Integral s d) (i : Integral t d) : Integral (add s t) d := by
  obtain ⟨q,m,k,r,u,v⟩ := h
  obtain ⟨p,n,j,a,b,c⟩ := i
  refine ⟨q+p,m+n,k+j,?_,?_,?_⟩ <;> simp only [add] <;> grind

theorem Integral.negative (h : Integral s d) : Integral (neg s) d := by
  obtain ⟨q,m,k,r,u,v⟩ := h
  refine ⟨-q,-m,-k,?_,?_,?_⟩ <;> simp only [neg] <;> grind

theorem Integral.conj (h : Integral s d) : Integral (bar s) (-d) := by
  obtain ⟨q,m,k,r,u,v⟩ := h
  refine ⟨q,-m,k,?_,?_,?_⟩ <;> simp only [bar] <;> grind

theorem Integral.loop (h : Integral s d) : Integral (shift s) (d+1/2) := by
  obtain ⟨q,m,k,r,u,v⟩ := h
  refine ⟨0,q,2*m-q,?_,?_,?_⟩ <;> simp only [shift] <;> grind

theorem Integral.curve (h : Integral s d) : ∃ k : Int, (k:Rat) = kappa s := by
  obtain ⟨q,m,k,r,u,v⟩ := h
  exact ⟨m^2-q*k,by unfold kappa; grind⟩

theorem Phase.integral (h : Phase s) : ∃ d, Integral s d := by
  obtain ⟨a|a,k⟩ := h <;> unfold kappa at k
  · exact ⟨s.l,1,0,0,by grind,by grind,by grind⟩
  · exact ⟨-s.l,-1,0,0,by grind,by grind,by grind⟩

theorem intZero (d : Rat) : Integral zero d := by
  refine ⟨0,0,0,?_,?_,?_⟩ <;> simp only [zero] <;> grind

theorem latH : Lattice H := by
  refine ⟨0,⟨1,0,0,?_,?_,?_⟩,intZero _⟩ <;> decide +kernel

theorem intP : Integral pos (1/2) := by
  refine ⟨1,0,0,?_,?_,?_⟩ <;> decide +kernel

theorem intM : Integral negHalf (-(1/2)) := by
  refine ⟨1,0,0,?_,?_,?_⟩ <;> decide +kernel

theorem Lattice.down (h : Lattice x) : Lattice (D x) := by
  obtain ⟨d,a,b⟩ := h
  refine ⟨-(1/2)+d,?_,?_⟩
  · have u : negHalf = (⟨1,-(1/2),1/8⟩ : J) := by unfold negHalf; rw [show (-1:Rat)/2 = -(1/2) by decide +kernel]
    have g := intM.times a
    rw [u] at g
    exact g
  rw [show -(1/2:Rat)+d+1/2 = d by grind]
  have t := (intP.times b).offset (-1)
  rw [show 1/2+(d+1/2)+((-1:Int):Rat) = d by grind] at t
  exact a.plus t

theorem Lattice.mir (h : Lattice x) : Lattice (mirror x) := by
  obtain ⟨d,a,b⟩ := h
  have t := b.conj.negative.offset 1
  rw [show -(d+1/2)+((1:Int):Rat) = -d+1/2 by grind] at t
  exact ⟨-d,a.conj,t⟩

theorem Lattice.back (h : Lattice x) : Lattice (B x) := by
  rw [← mir_mir (B x),mir_B]
  exact h.mir.down.mir

theorem Lattice.rot (h : Lattice x) : Lattice (S x) := by
  obtain ⟨d,a,b⟩ := h
  refine ⟨d+1/2,b,?_⟩
  rw [show d+1/2+1/2=d+((1:Int):Rat) by grind]
  exact a.negative.offset 1

theorem Lattice.scaled (h : Lattice x) (q : Phase s) : Lattice (scale s x) := by
  obtain ⟨d,a,b⟩ := h
  obtain ⟨e,g⟩ := q.integral
  refine ⟨e+d,g.times a,?_⟩
  rw [show e+d+1/2=e+(d+1/2) by grind]
  exact g.times b

theorem Lattice.sum (h : Lattice x) (k : Lattice y) : Lattice (join x y) := by
  obtain ⟨d,a,b⟩ := h
  obtain ⟨e,p,q⟩ := k
  refine ⟨d+e,a.times p,?_⟩
  have l := a.times q
  have r := b.times p
  have z := (b.times q).loop.offset (-1)
  rw [show d+(e+1/2)=d+e+1/2 by grind] at l
  rw [show d+1/2+e=d+e+1/2 by grind] at r
  rw [show d+1/2+(e+1/2)+1/2+((-1:Int):Rat)=d+e+1/2 by grind] at z
  exact (l.plus r).plus z

theorem Lattice.closed (h : Lattice x) (k : Lattice y) : ∃ n : Int, (n:Rat) = kappa (pair x y) := by
  obtain ⟨_,u,v⟩ := h.sum k
  exact (v.plus u.loop.negative).curve

theorem Lattice.coords (h : Lattice x) : ∃ a : V, At x a := by
  obtain ⟨_,⟨q,_,_,r,_⟩,⟨p,_,_,u,_⟩⟩ := h
  exact ⟨⟨q,p⟩,r,u⟩

theorem At.sum (h : At x a) (k : At y b) : At (join x y) (a.sum b) := by
  simp only [At,V.sum,join,add,mul,shift] at *
  grind

theorem At.unit (h : At x a) (k : At y b) :
    Det x y ↔ V.UnitVal (a.pair b) := by
  have v : (pair x y).c = (a.pair b : Rat) := by
    simp only [At,pair,join,mul,add,shift,neg,V.pair] at *
    grind
  unfold Det V.UnitVal
  rw [v]
  constructor
  · rintro (e|e)
    · exact Or.inl (Rat.intCast_inj.mp (by simpa using e))
    · exact Or.inr (Rat.intCast_inj.mp (by simpa using e))
  · rintro (e|e) <;> rw [e] <;> decide +kernel

theorem up_eq (x : C) : U x = N (S (B (S x))) := by
  apply eqC <;> simp only [U,N,Exceptional.minus,S,rotate,B,Exceptional.inverseTwist,
    neg,add,mul] <;> grind

theorem Lattice.negative (h : Lattice x) : Lattice (N x) := by
  obtain ⟨d,a,b⟩ := h
  exact ⟨d,a.negative,b.negative⟩

theorem Positive.lattice (h : Positive x) : Lattice x := by
  induction h with
  | cross g => exact latH.down.scaled g
  | down _ i => exact i.down
  | up _ i => rw [up_eq]; exact i.rot.back.rot.negative

theorem Rational.lattice (h : Rational x) : Lattice x := by
  cases h with
  | hor a =>
    obtain ⟨d,j⟩ := a.integral
    exact ⟨d,j,intZero _⟩
  | ver a =>
    obtain ⟨d,j⟩ := a.integral
    refine ⟨d-1/2,intZero _,?_⟩
    rwa [show d-1/2+1/2 = d by grind]
  | plus a => exact a.lattice
  | minus a => exact a.lattice.mir

end Jones.Arborescent.Raw
