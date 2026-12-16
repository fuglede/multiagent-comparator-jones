import Proofs.ConwayExceptional
import Proofs.ConwayClosure
import Proofs.ConwayAssembly

/-!
A normal form for the orbit of the horizontal bracket column. The
subtractive generators D and U have positive matrices at zero.
This proof uses only their actions on jets, including all signs.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

abbrev C := Col Rat
abbrev J := Jet Rat
abbrev H : C := horizontal
abbrev I : C := vertical
abbrev D : C → C := twist (1/2) (1/8)
abbrev B := Exceptional.inverseTwist
abbrev N := Exceptional.minus
abbrev S : C → C := rotate
def U (x : C) : C := ⟨add (mul ⟨1,-1/2,1/8⟩ x.a) x.b,mul ⟨1,1/2,1/8⟩ x.b⟩
def bar (z : J) : J := ⟨z.c,-z.l,z.q⟩
def mirror (x : C) : C := ⟨bar x.a,neg (bar x.b)⟩
def swap (x : C) : C := ⟨bar x.b,bar x.a⟩
def scale (g : J) (x : C) : C := ⟨mul g x.a,mul g x.b⟩
def Phase (g : J) : Prop := (g.c = 1 ∨ g.c = -1) ∧ kappa g = 0

def pos : J := ⟨1,1/2,1/8⟩
def negHalf : J := ⟨1,-1/2,1/8⟩
def zero : J := ⟨0,0,0⟩
def one : J := ⟨1,0,0⟩
theorem pos_ok : Phase pos := by unfold Phase; decide +kernel
theorem neg_ok : Phase negHalf := by unfold Phase; decide +kernel
theorem one_ok : Phase one := by unfold Phase; decide +kernel
theorem Phase.mul' {g h : J} (a : Phase g) (b : Phase h) : Phase (mul g h) :=
  ⟨by have := a.1; have := b.1; simp only [mul]; grind,
   by rw [kappa_mul,a.2,b.2]; grind⟩
theorem Phase.neg' {g : J} (a : Phase g) : Phase (neg g) := by
  simp only [Phase,kappa,neg] at *; grind
theorem Phase.bar' {g : J} (a : Phase g) : Phase (bar g) := by
  simp only [Phase,kappa,bar] at *; grind

theorem eqC {x y : C} (a : x.a.c = y.a.c) (b : x.a.l = y.a.l)
    (c : x.a.q = y.a.q) (d : x.b.c = y.b.c) (e : x.b.l = y.b.l)
    (g : x.b.q = y.b.q) : x = y := by
  cases x with
  | mk u v =>
    cases y with
    | mk r s =>
      cases u; cases v; cases r; cases s
      simp_all

inductive Positive : C → Prop
  | cross {g : J} : Phase g → Positive (scale g (D H))
  | down {x : C} : Positive x → Positive (D x)
  | up {x : C} : Positive x → Positive (U x)

inductive Rational : C → Prop
  | hor {g : J} : Phase g → Rational ⟨g,zero⟩
  | ver {g : J} : Phase g → Rational ⟨zero,g⟩
  | plus {x : C} : Positive x → Rational x
  | minus {x : C} : Positive x → Rational (mirror x)

variable {x y : C} {g : J}

theorem scale_D (g : J) (x : C) : scale g (D x) = D (scale g x) := by
  apply eqC <;> simp only [D,twist,scale,mul,add] <;> grind
theorem scale_U (g : J) (x : C) : scale g (U x) = U (scale g x) := by
  apply eqC <;> simp only [U,scale,mul,add] <;> grind
theorem scale_mul (g h : J) (x : C) : scale g (scale h x) = scale (mul g h) x := by
  apply eqC <;> simp only [scale,mul] <;> grind

theorem Positive.scaled (p : Positive x) (h : Phase g) : Positive (scale g x) := by
  induction p with
  | cross a => rw [scale_mul]; exact .cross (h.mul' a)
  | down _ i => rw [scale_D]; exact .down i
  | up _ i => rw [scale_U]; exact .up i

theorem Positive.swapped (p : Positive x) : Positive (swap x) := by
  induction p with
  | @cross g a =>
    have e : swap (scale g (D H)) = scale (mul (bar g) pos) (D H) := by
      apply eqC <;> simp only [swap,bar,scale,pos,D,twist,H,horizontal,mul,add] <;> grind
    rw [e]; exact .cross (a.bar'.mul' pos_ok)
  | @down x _ i =>
    have e : swap (D x) = U (swap x) := by
      apply eqC <;> simp only [swap,bar,D,twist,U,mul,add] <;> grind
    rw [e]; exact .up i
  | @up x _ i =>
    have e : swap (U x) = D (swap x) := by
      apply eqC <;> simp only [swap,bar,D,twist,U,mul,add] <;> grind
    rw [e]; exact .down i

theorem mir_mir (x : C) : mirror (mirror x) = x := by
  apply eqC <;> simp only [mirror,bar,neg] <;> grind
theorem mir_B (x : C) : mirror (B x) = D (mirror x) := by
  apply eqC <;> simp only [mirror,bar,neg,D,twist,B,Exceptional.inverseTwist,mul,add] <;> grind

theorem Rational.mir (p : Rational x) : Rational (mirror x) := by
  cases p with
  | hor a => exact .hor a.bar'
  | ver a => exact .ver a.bar'.neg'
  | plus a => exact .minus a
  | minus a => rw [mir_mir]; exact .plus a

theorem Rational.scaled (p : Rational x) (h : Phase g) : Rational (scale g x) := by
  cases p with
  | @hor z a =>
    rw [show scale g ⟨z,zero⟩ = ⟨mul g z,zero⟩ by
      apply eqC <;> simp only [scale,mul,zero] <;> grind]
    exact .hor (h.mul' a)
  | @ver z a =>
    rw [show scale g ⟨zero,z⟩ = ⟨zero,mul g z⟩ by
      apply eqC <;> simp only [scale,mul,zero] <;> grind]
    exact .ver (h.mul' a)
  | plus a => exact .plus (a.scaled h)
  | @minus z a =>
    rw [show scale g (mirror z) = mirror (scale (bar g) z) by
      apply eqC <;> simp only [mirror,bar,neg,scale,mul] <;> grind]
    exact .minus (a.scaled h.bar')

theorem Rational.negative (p : Rational x) : Rational (N x) := by
  rw [show N x = scale (neg one) x by
    apply eqC <;> simp only [N,Exceptional.minus,neg,one,scale,mul] <;> grind]
  exact p.scaled one_ok.neg'

theorem Rational.rot (p : Rational x) : Rational (S x) := by
  cases p with
  | hor a => exact .ver a.neg'
  | ver a => exact .hor a
  | plus a =>
    rw [show S x = mirror (swap x) by
      apply eqC <;> simp only [mirror,bar,neg,swap,S,rotate] <;> grind]
    exact .minus a.swapped
  | @minus z a =>
    rw [show S (mirror z) = N (swap z) by rfl]
    exact (Rational.plus a.swapped).negative

theorem cancel (x : C) : D (B x) = x ∧ B (D x) = x := Exceptional.inverse x

theorem Positive.back (p : Positive x) : Rational (B x) := by
  cases p with
  | @cross z a =>
    rw [scale_D,(cancel _).2,show scale z H = ⟨z,zero⟩ by
      apply eqC <;> simp only [H,horizontal,scale,mul,zero] <;> grind]
    exact .hor a
  | down p => rw [(cancel _).2]; exact .plus p
  | @up z p =>
    rw [show B (U z) = mirror (U (swap z)) by
      apply eqC <;> simp only [B,Exceptional.inverseTwist,U,swap,mirror,bar,mul,add,neg] <;> grind]
    exact .minus (.up p.swapped)

theorem Rational.down (p : Rational x) : Rational (D x) := by
  cases p with
  | @hor z a =>
    rw [show D ⟨z,zero⟩ = scale z (D H) by
      apply eqC <;> simp only [H,horizontal,scale,D,twist,add,mul,zero] <;> grind]
    exact .plus (.cross a)
  | @ver z a =>
    rw [show D ⟨zero,z⟩ = ⟨zero,mul pos z⟩ by
      apply eqC <;> simp only [D,twist,add,mul,zero,pos] <;> grind]
    exact .ver (pos_ok.mul' a)
  | plus p => exact .plus (.down p)
  | minus p => rw [← mir_B]; exact p.back.mir

theorem Rational.back (p : Rational x) : Rational (B x) := by
  rw [← mir_mir (B x),mir_B]
  exact p.mir.down.mir

theorem rationalH : Rational H := .hor one_ok
theorem rationalI : Rational I := .ver one_ok

theorem f_N (x : C) : f (N x) = f x := by simp only [N,Exceptional.minus,f,neg]; grind
theorem f_mir (x : C) : f (mirror x) = f x := by simp only [mirror,bar,neg,f]; grind
theorem f_D (x : C) : f (D x) = f x := f_twist _ _ (by decide +kernel) x
theorem f_B (x : C) : f (B x) = f x := by rw [← f_D (B x),(cancel x).1]
theorem f_U (x : C) : f (U x) = f x := by simp only [U,f,add,mul]; grind
theorem Positive.flat (p : Positive x) : f x = -1 := by
  induction p with
  | @cross g h =>
    simp only [scale,D,twist,mul,add,H,horizontal,f]
    have := h.1
    grind
  | down _ h => rwa [f_D]
  | up _ h => rwa [f_U]
theorem Rational.flat (p : Rational x) : f x = -1 := by
  cases p with
  | hor a | ver a => have := a.1; simp only [f,zero]; grind
  | plus a => exact a.flat
  | minus a => rw [f_mir]; exact a.flat

theorem Positive.signs (h : Positive x) :
    (1 ≤ x.a.c ∧ 1 ≤ x.b.c) ∨ (x.a.c ≤ -1 ∧ x.b.c ≤ -1) := by
  induction h with
  | cross a =>
    have := a.1
    simp only [scale,D,twist,mul,add,H,horizontal]; grind
  | down _ i => simp only [D,twist,mul,add]; grind
  | up _ i => simp only [U,mul,add]; grind

theorem Rational.axis (h : Rational x) (q : x.b.c = 0) : Phase x.a ∧ x.b = zero := by
  cases h with
  | hor h => exact ⟨h,rfl⟩
  | ver h => have := h.1; grind
  | plus a => have := a.signs; grind
  | minus a => have := a.signs; simp only [mirror,bar,neg] at q; grind

theorem Rational.infinity (h : Rational x) (q : x.a.c = 0) : Phase x.b ∧ x.a = zero := by
  cases h with
  | ver h => exact ⟨h,rfl⟩
  | hor h => have := h.1; grind
  | plus a => have := a.signs; grind
  | minus a => have := a.signs; simp only [mirror,bar] at q; grind

theorem Positive.unit_a (h : Positive x) (q : x.a.c = 1 ∨ x.a.c = -1) :
    kappa x.a = 0 := by
  induction h with
  | cross g =>
    have := g.2
    simp only [scale,D,twist,mul,add,H,horizontal,kappa] at *; grind
  | down _ i =>
    have k := i (by simp only [D,twist,mul] at q; grind)
    simp only [D,twist,kappa,mul] at k ⊢; grind
  | up h _ => have := h.signs; simp only [U,mul,add] at q; grind

theorem Rational.unit_a (h : Rational x) (q : x.a.c = 1 ∨ x.a.c = -1) :
    kappa x.a = 0 := by
  cases h with
  | hor g => exact g.2
  | ver _ => change kappa zero = 0; decide +kernel
  | plus a => exact a.unit_a q
  | minus a =>
    have := a.unit_a q
    simp only [kappa,mirror,bar] at *
    grind

theorem Rational.unit_b (h : Rational x) (q : x.b.c = 1 ∨ x.b.c = -1) :
    kappa x.b = 0 := h.rot.unit_a q

end Jones.Arborescent.Raw
