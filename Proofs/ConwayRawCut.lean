import Proofs.ConwayPhaseLattice

/-!
Direct polarization of the unnormalized pairing. The constant columns
are arbitrary, and no gluing equation or normalized diagram is assumed.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

def K (x y : C) := kappa (pair x y)
def Matches (x y : C) := x.a.c = y.a.c ∧ x.b.c = y.b.c
variable {x y z a b : C}

theorem same_cut (x y a b : C) (u : Matches x a) (v : Matches y b) :
    2*(K x y - K x b - K a y + K a b) = (f x-f a)*(f y-f b) := by
  obtain ⟨p,q⟩ := u
  obtain ⟨r,s⟩ := v
  simp only [K,kappa,pair,join,shift,mul,add,neg,f,p,q,r,s]
  grind

theorem commute (x y : C) : pair x y = pair y x := by
  have e : join x y = join y x := by
    apply eqC <;> simp only [join,add,shift,mul] <;> grind
  unfold pair
  rw [e]

theorem add_comm (x y : C) : join x y = join y x := by
  apply eqC <;> simp only [join,add,shift,mul] <;> grind

theorem assoc (x y z : C) : join (join x y) z = join x (join y z) := by
  apply eqC <;> simp only [join,add,shift,mul] <;> grind

theorem addH (x : C) : join H x = x := by
  apply eqC <;> simp only [join,add,shift,mul,H,horizontal] <;> grind

theorem slide (x y z : C) : pair (join x y) z = pair x (join y z) := by
  unfold pair
  rw [assoc]

theorem eqJ {x y : J} (p : x.c = y.c) (q : x.l = y.l) (r : x.q = y.q) : x = y := by
  cases x; cases y; simp_all

theorem pair_D (x y : C) : pair (D x) y = pair x (D y) := by
  apply eqJ <;> simp only [pair,join,shift,mul,neg,add,D,twist] <;> grind

theorem pair_B (x y : C) : pair (B x) y = pair x (B y) := by
  have e := pair_D (B x) (B y)
  rw [(cancel x).1,(cancel y).1] at e
  exact e.symm

theorem pair_S (x y : C) : pair (S x) y = pair x (S y) := by
  apply eqJ <;> simp only [pair,join,shift,mul,neg,add,S,rotate] <;> grind

theorem pair_U (x y : C) : pair (U x) y = pair x (U y) := by
  apply eqJ <;> simp only [pair,join,shift,mul,neg,add,U] <;> grind

theorem pair_N (x y : C) : pair (N x) y = neg (pair x y) := by
  apply eqJ <;> simp only [pair,join,shift,mul,neg,add,N,Exceptional.minus] <;> grind

theorem pair_mir (x y : C) : pair (mirror x) (mirror y) = neg (bar (pair x y)) := by
  apply eqJ <;> simp only [pair,join,shift,mul,neg,add,mirror,bar] <;> grind

theorem pair_phase (g : J) (x y : C) : pair (scale g x) y = mul g (pair x y) := by
  apply eqJ <;> simp only [pair,join,shift,mul,neg,add,scale] <;> grind

theorem add_D (x y : C) : join (D x) y = D (join x y) := by
  apply eqC <;> simp only [join,shift,mul,add,D,twist] <;> grind

theorem add_B (x y : C) : join (B x) y = B (join x y) := by
  rw [← (cancel (join (B x) y)).2,← add_D,(cancel _).1]

theorem add_mir (x y : C) : join (mirror x) (mirror y) = mirror (join x y) := by
  apply eqC <;> simp only [join,shift,mul,neg,add,mirror,bar] <;> grind

theorem add_N (x y : C) : join (N x) y = N (join x y) := by
  apply eqC <;> simp only [join,shift,mul,neg,add,N,Exceptional.minus] <;> grind

theorem add_phase (g : J) (x y : C) : join (scale g x) y = scale g (join x y) := by
  apply eqC <;> simp only [join,shift,mul,add,scale] <;> grind

theorem scale_H (g : J) : scale g H = ⟨g,zero⟩ := by
  apply eqC <;> simp only [scale,mul,H,horizontal,zero] <;> grind
theorem scale_I (g : J) : scale g I = ⟨zero,g⟩ := by
  apply eqC <;> simp only [scale,mul,I,vertical,zero] <;> grind

theorem Det.symm (h : Det x y) : Det y x := by unfold Det at *; rwa [commute]
theorem K_symm (x y : C) : K x y = K y x := congrArg kappa (commute x y)
theorem K_N (x y : C) : K (N x) y = K x y := by
  unfold K
  rw [pair_N]
  simp only [kappa,neg]; grind
theorem K_mir (x y : C) : K (mirror x) (mirror y) = K x y := by
  unfold K
  rw [pair_mir]
  simp only [kappa,neg,bar]; grind

theorem K_H (r : Rational y) (h : Det H y) : K H y = 0 := by
  have b : y.b.c = 1 ∨ y.b.c = -1 := by
    simp only [Det,pair,join,H,horizontal,neg,shift,add,mul] at h; grind
  have k := r.unit_b b
  have g := r.flat
  simp only [f,K,kappa,pair,join,H,horizontal,neg,shift,add,mul] at k g ⊢
  grind

theorem K_I (r : Rational y) (h : Det I y) : K I y = 0 := by
  have b : y.a.c = 1 ∨ y.a.c = -1 := by
    simp only [Det,pair,join,I,vertical,neg,shift,add,mul] at h; grind
  have k := r.unit_a b
  have g := r.flat
  simp only [f,K,kappa,pair,join,I,vertical,neg,shift,add,mul] at k g ⊢
  grind

theorem K_scale {g : J} (p : Phase g) (x y : C) : K (scale g x) y = K x y := by
  unfold K
  rw [pair_phase,kappa_mul,p.2]
  have := p.1
  grind

theorem det_scale {g : J} (p : Phase g) (h : Det (scale g x) y) : Det x y := by
  unfold Det at *
  rw [pair_phase] at h
  have := p.1
  simp only [mul] at h
  grind

theorem Rational.up (h : Rational x) : Rational (U x) := by
  rw [up_eq]; exact h.rot.back.rot.negative

theorem Positive.cap (p : Positive x) (r : Rational y) (h : Det x y) : K x y = 0 := by
  induction p generalizing y with
  | cross g =>
    rw [K_scale g]
    have e := det_scale g h
    unfold Det at e
    unfold K
    rw [pair_D] at e ⊢
    exact K_H r.down e
  | down _ i =>
    unfold K; unfold Det at h; rw [pair_D] at h ⊢
    exact i r.down h
  | up _ i =>
    unfold K; unfold Det at h; rw [pair_U] at h ⊢
    exact i r.up h

theorem rational_cap (p : Rational x) (r : Rational y) (h : Det x y) : K x y = 0 := by
  cases p with
  | @hor g u =>
    rw [← scale_H g] at h ⊢
    rw [K_scale u]; exact K_H r (det_scale u h)
  | @ver g u =>
    rw [← scale_I g] at h ⊢
    rw [K_scale u]; exact K_I r (det_scale u h)
  | plus u => exact u.cap r h
  | @minus z u =>
    rw [← mir_mir y] at h ⊢
    rw [K_mir]
    apply u.cap r.mir
    unfold Det at *
    rw [pair_mir] at h
    simp only [neg,bar] at h; grind

/-- Deletion formula on arbitrary columns with the actual signs.
This version does not assume the caps have zero curvature. -/
theorem cut (u : Matches x a) (v : Matches y b) (p : Rational a) (q : Rational b)
    (h : Det x y) :
    2*(K x y - K x b - K a y) = (f x+1)*(f y+1) := by
  have e : Det a b := by
    simp only [Matches,Det,pair,join,add,mul,neg,shift] at u v h ⊢
    grind
  have t := same_cut x y a b u v
  rw [p.flat,q.flat,rational_cap p q e] at t
  grind

end Jones.Arborescent.Raw
