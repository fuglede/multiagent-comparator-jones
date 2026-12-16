import Proofs.ConwayRawCut

/-!
Derive the exponent support from the two positive moves in ConwayOrbit.
Every rational column of positive horizontal mass supplies the moment
witness used by the variance estimate. No exponent data are assumed.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

open Box (Moments)
variable {n m q l r a b c d e : Rat} {x : C} {z u : J}

theorem wider (h : Moments n q l r) (p : n ≤ m) : Moments m q l r := by
  induction h with
  | empty => exact .empty
  | append _ t f i => exact .append i t (by grind)

theorem concat (h : Moments n q l r) (k : Moments n a b c) :
    Moments n (q+a) (l+b) (r+c) := by
  induction k with
  | empty => simpa only [Rat.add_zero] using h
  | @append q' l' r' i _ t f j =>
    have w := j.append t f
    rwa [show q+(q'+1) = q+q'+1 by grind, show l+(l'+i) = l+l'+i by grind,
      show r+(r'+i^2) = r+r'+i^2 by grind]

theorem raised (h : Moments n q l r) : Moments (n+1) q (l+q) (r+2*l+q) := by
  induction h with
  | empty =>
    have e : (0:Rat)+0=0 := by decide +kernel
    rw [e,show (0:Rat)+2*0+0 = 0 by decide +kernel]
    exact .empty
  | @append q l r i _ t f j =>
    have w := j.append (i := i+1) (by grind) (by grind)
    rwa [show l+i+(q+1) = l+q+(i+1) by grind,
      show r+i^2+2*(l+i)+(q+1)=r+2*l+q+(i+1)^2 by grind]

theorem reflected (h : Moments n q l r) :
    Moments n q (q*n-l) (q*n^2-2*n*l+r) := by
  induction h with
  | empty =>
    rw [show (0:Rat)*n-0=0 by grind,show 0*n^2-2*n*0+0=0 by grind]
    exact .empty
  | @append q l r i _ t f j =>
    have w := j.append (i := n-i) (by grind) (by grind)
    rwa [show (q+1)*n-(l+i) = q*n-l+(n-i) by grind,
      show (q+1)*n^2-2*n*(l+i)+(r+i^2)=q*n^2-2*n*l+r+(n-i)^2 by grind]

def Track (z : J) (d n : Rat) : Prop :=
  ∃ l r, Moments n z.c l r ∧ z.l = l+d*z.c ∧ 2*z.q = r+2*d*l+d^2*z.c

theorem Track.grow (h : Track z d n) (p : n ≤ m) : Track z d m := by
  obtain ⟨l,r,a,b⟩ := h
  exact ⟨l,r,wider a p,b⟩
theorem Track.sum (h : Track z d n) (g : Track u d n) : Track (add z u) d n := by
  obtain ⟨l,r,a,b,c⟩ := h
  obtain ⟨s,t,e,f,j⟩ := g
  exact ⟨l+s,r+t,concat a e,by simp only [add]; grind,by simp only [add]; grind⟩

theorem Track.lift (h : Track z d n) : Track z (d-1) (n+1) := by
  obtain ⟨l,r,a,b,c⟩ := h
  exact ⟨_,_,raised a,by grind,by grind⟩
theorem Track.reflect (h : Track z d n) : Track (bar z) (-d-n) n := by
  obtain ⟨l,r,a,b,c⟩ := h
  exact ⟨_,_,reflected a,by simp only [bar]; grind,by simp only [bar]; grind⟩

theorem Track.phase (h : Track z d n) (p : u.c = 1) (k : kappa u = 0) :
    Track (mul u z) (d+u.l) n := by
  obtain ⟨l,r,a,b,c⟩ := h
  have t : (mul u z).c = z.c := by simp only [mul,p]; grind
  unfold kappa at k
  refine ⟨l,r,by rwa [t],?_,?_⟩ <;> simp only [mul] <;> grind

theorem Track.left (h : Track z d n) : Track (mul ⟨1,-(1/2),1/8⟩ z) (d-1/2) n := by
  have t := h.phase (u := ⟨1,-(1/2),1/8⟩) rfl (by decide +kernel)
  rwa [show d-1/2 = d+ -(1/2) by grind]

theorem Track.right (h : Track z (d+1/2) n) :
    Track (mul ⟨1,1/2,1/8⟩ z) d (n+1) := by
  have t := (h.phase (u := pos) rfl pos_ok.2).lift
  rwa [show d+1/2+pos.l-1 = d by simp only [pos]; grind] at t

theorem track_one (h : z.c = 1) (k : kappa z = 0) : Track z z.l 0 := by
  have v := Moments.append (N := (0:Rat)) .empty (i := 0) (by decide) (by decide)
  rw [show (0:Rat)+1=1 by decide +kernel,show (0:Rat)+0=0 by decide +kernel,
    show (0:Rat)+0^2=0 by decide +kernel] at v
  unfold kappa at k
  exact ⟨0,0,by rwa [h],by grind,by grind⟩

/-- Simultaneous width bound. The common bound for the second
coordinate is used when the upper move adds the two coordinates. -/
theorem Positive.support (p : Positive x) (t : 1 ≤ x.a.c) :
    ∃ d, Track x.a d (x.a.c-1) ∧ Track x.b (d+1/2) (max x.a.c x.b.c-1) := by
  induction p with
  | @cross g h =>
    have a : (scale g (D H)).a.c = g.c := by
      simp only [scale,D,twist,mul,H,horizontal]; grind
    have b : (scale g (D H)).b.c = g.c := by
      simp only [scale,D,twist,mul,H,horizontal,add]; grind
    have i : g.c = 1 := by have := h.1; grind
    have y := Positive.cross h
    have u := track_one (a.trans i) (y.unit_a <| Or.inl (a.trans i))
    have v := track_one (b.trans i) ((Rational.plus y).unit_b <| Or.inl (b.trans i))
    have w : (scale g (D H)).a.l+1/2 = (scale g (D H)).b.l := by
      simp only [scale,D,twist,mul,H,horizontal,add]; grind
    refine ⟨_,u.grow (by grind),?_⟩
    rw [w]
    exact v.grow (by grind)
  | @down x h ih =>
    have e : (D x).a.c=x.a.c := by simp only [D,twist,mul]; grind
    have f : (D x).b.c=x.a.c+x.b.c := by simp only [D,twist,add,mul]; grind
    have s := h.signs
    obtain ⟨d,a,b⟩ := ih (by grind)
    refine ⟨d-1/2,a.left.grow (by grind),?_⟩
    rw [show d-1/2+1/2 = d by grind]
    exact (a.grow (by grind)).sum (b.right.grow (by grind))
  | @up x h ih =>
    have e : (U x).a.c=x.a.c+x.b.c := by simp only [U,mul,add]; grind
    have f : (U x).b.c=x.b.c := by simp only [U,mul]; grind
    have s := h.signs
    obtain ⟨d,a,b⟩ := ih (by grind)
    have j := b.lift
    rw [show d+1/2-1 = d-1/2 by grind] at j
    have w := a.left
    rw [show -(1/2:Rat) = -1/2 by decide +kernel] at w
    refine ⟨d-1/2,(w.grow (by grind)).sum (j.grow (by grind)),?_⟩
    rw [show d-1/2+1/2=d by grind]
    exact b.right.grow (by grind)

theorem Rational.exponents (p : Rational x) (t : 1 ≤ x.a.c) : Box.Positive x := by
  cases p with
  | hor a =>
    have u := a.1
    have v := track_one (by grind) a.2
    exact ⟨_,v.grow (by grind)⟩
  | ver _ => simp only [zero] at t; grind
  | plus h =>
    obtain ⟨_,a,_⟩ := h.support t
    exact ⟨_,a⟩
  | minus h =>
    obtain ⟨_,a,_⟩ := h.support t
    exact ⟨_,a.reflect⟩

end Jones.Arborescent.Raw
