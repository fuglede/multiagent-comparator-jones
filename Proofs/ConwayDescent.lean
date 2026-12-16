import Proofs.ConwaySupport

/-!
Nearest-integer descent from an arbitrary rational column. Shifting,
mirroring and rotating act on the actual jets throughout.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

open Box (Log Descent)
variable {x y : C} {a b t c l : Rat}

theorem log_D (h : Log x t c l) : Log (D x) (t+1) c l := by
  constructor <;> simp only [D,twist,mul,add,h.slope,h.linear,h.quadratic,Box.second,Box.third] <;> grind
theorem log_B (h : Log x t c l) : Log (B x) (t-1) c l := by
  constructor <;> simp only [B,Exceptional.inverseTwist,mul,neg,add,h.slope,h.linear,
    h.quadratic,Box.second,Box.third] <;> grind
theorem log_mirror (h : Log x t c l) : Log (mirror x) (-t) c (-l) := by
  constructor <;> simp only [mirror,neg,bar,h.slope,h.linear,h.quadratic,Box.second,Box.third] <;> grind

/-- Two mutually inverse powers of the elementary twist. -/
inductive Powers : Int → (C → C) → (C → C) → Prop
  | start : Powers 0 id id
  | forward {n F G} : Powers n F G → Powers (n+1) (fun x => D (F x)) (fun x => B (G x))
  | reverse {n F G} : Powers n F G → Powers (n-1) (fun x => B (F x)) (fun x => D (G x))

theorem powers (n : Int) : ∃ F G, Powers n F G := by
  have a (k : Nat) : ∃ F G, Powers k F G := by
    induction k with
    | zero => exact ⟨_,_,.start⟩
    | succ k i => obtain ⟨_,_,h⟩ := i; exact ⟨_,_,h.forward⟩
  have b (k : Nat) : ∃ F G, Powers (-(k:Int)) F G := by
    induction k with
    | zero => exact ⟨_,_,.start⟩
    | succ k i =>
      obtain ⟨_,_,h⟩ := i
      rw [show -(↑(k+1):Int) = -(k:Int)-1 by omega]
      exact ⟨_,_,h.reverse⟩
  cases n with
  | ofNat k => exact a k
  | negSucc k => exact b (k+1)

variable {n : Int} {F G : C → C}
theorem Powers.flip (p : Powers n F G) : Powers (-n) G F := by
  induction p with
  | start => exact .start
  | @forward n _ _ _ i => rw [show -(n+1) = -n-1 by omega]; exact i.reverse
  | @reverse n _ _ _ i => rw [show -(n-1) = -n+1 by omega]; exact i.forward

theorem Powers.rat (p : Powers n F G) (r : Rational x) : Rational (F x) := by
  induction p with
  | start => exact r
  | forward _ i => exact i.down
  | reverse _ i => exact i.back
theorem Powers.log (p : Powers n F G) (r : Log x t c l) : Log (F x) (t+n) c l := by
  induction p with
  | start => rwa [show t+((0:Int):Rat)=t by grind]
  | @forward n _ _ _ i =>
    rw [show t+((n+1:Int):Rat)=t+n+1 by grind]
    exact log_D i
  | @reverse n _ _ _ i =>
    rw [show t+((n-1:Int):Rat)=t+n-1 by grind]
    exact log_B i
theorem Powers.coords (p : Powers n F G) (x : C) :
    (F x).a.c=x.a.c ∧ (F x).b.c=x.b.c+n*x.a.c := by
  induction p with
  | start => simp only [id]; grind
  | forward _ i => simp only [D,twist,mul,add]; grind
  | reverse _ i => simp only [B,Exceptional.inverseTwist,neg,mul,add]; grind

theorem inverse {r : Rat} (h : r ≠ 0) : ∃ z, r*z = 1 := by
  exact ⟨r⁻¹,Rat.mul_inv_cancel _ h⟩

theorem logs (x : C) (h : x.a.c ≠ 0) : ∃ t c l, Log x t c l := by
  obtain ⟨e,j⟩ := inverse h
  let t := e*x.b.c
  let c := e*(x.b.l-x.a.l*t)-t^2/2
  let l := e*(x.b.q-x.a.q*t-x.a.l*Box.second t c)-t*c-t^3/6+t/24
  refine ⟨t,c,l,?_,?_,?_⟩
  · unfold t; grind
  · unfold Box.second c; grind
  · unfold Box.third l; grind

theorem center (q p : Int) (a : 1 ≤ q) :
    ∃ n : Int, -q ≤ 2*(p+n*q) ∧ 2*(p+n*q) ≤ q := by
  have r := Int.emod_nonneg p (show q ≠ 0 by omega)
  have f := Int.emod_lt_of_pos p a
  have e := Int.emod_add_mul_ediv p q
  by_cases k : 2*(p%q) ≤ q
  · exact ⟨-(p/q),by grind⟩
  · exact ⟨-(p/q)-1,by grind⟩

private theorem terminal (r : Rational x) (a : 1 ≤ x.a.c)
    (b : x.b.c = 0) (h : Log x t c l) : Descent x.a.c l := by
  obtain ⟨⟨p,_⟩,q⟩ := r.axis b
  have i : x.a.c = 1 := by grind
  obtain ⟨u,v,w⟩ := h
  simp only [q,zero,i,Box.second,Box.third] at u v w
  have z : l = 0 := by grind
  rw [i,z]; exact .start

theorem Rational.descent {x : C} {t c l : Rat} (r : Rational x) (a : 1 ≤ x.a.c)
    (h : Log x t c l) : Descent x.a.c l := by
  obtain ⟨⟨q,p⟩,u,v⟩ := r.lattice.coords
  change x.a.c = q at u
  change x.b.c = p at v
  have j : 1 ≤ q := by
    apply Rat.intCast_le_intCast.mp; rw [← u]; simpa using a
  obtain ⟨n,d,e⟩ := center q p j
  obtain ⟨F,G,w⟩ := powers n
  obtain ⟨f,g⟩ := w.coords x
  have step {y : C} {t' l' : Rat} (s : Rational y) (i : y.a.c = x.a.c)
      (k : Log y t' c l') (b : 0 ≤ y.b.c) (m : 2*y.b.c ≤ x.a.c) :
      Descent y.a.c l' := by
    by_cases z : y.b.c = 0
    · exact terminal s (by grind) z k
    obtain ⟨⟨_,p'⟩,_,vv⟩ := s.lattice.coords
    change y.b.c = p' at vv
    have j' : 0 < p' := by
      apply Rat.intCast_lt_intCast.mp; rw [← vv]; grind
    have z' : 1 ≤ y.b.c := by
      rw [vv]; have := Rat.intCast_le_intCast.mpr (show 1 ≤ p' by omega)
      simpa using this
    obtain ⟨t'',c'',l'',h'⟩ := logs (S y) z
    have prev := s.rot.descent z' h'
    have size : y.b.c = 1 ∨ 2 ≤ y.b.c := by
      by_cases v' : p' = 1
      · left; rw [vv,v']; decide +kernel
      · have := Rat.intCast_le_intCast.mpr (show 2 ≤ p' by omega)
        rw [vv]; right; simpa using this
    exact .step (by grind) size k.slope.symm (k.quad s.flat)
      (Box.rotation k h' (by grind)) prev
  have k := w.log h
  have u' : (F x).b.c = ((p+n*q:Int):Rat) := by grind
  have d' := Rat.intCast_le_intCast.mpr d
  have e' := Rat.intCast_le_intCast.mpr e
  by_cases z : 0 ≤ (F x).b.c
  · rw [← f]; exact step (w.rat r) f k z (by grind)
  · have l1 : (mirror (F x)).a.c = x.a.c := f
    have l2 : (mirror (F x)).b.c = -(F x).b.c := rfl
    have m := step (w.rat r).mir l1 (log_mirror k) (by grind) (by grind)
    rw [l1] at m
    simpa using Descent.mirror m
termination_by (x.a.c.floor).toNat
decreasing_by
  change (y.b.c.floor).toNat < (x.a.c.floor).toNat
  have hh : 2*p' ≤ q := by
    apply Rat.intCast_le_intCast.mp; rw [← u]; grind
  rw [vv,u,Rat.floor_intCast,Rat.floor_intCast]
  omega

theorem Rational.data (r : Rational x) (a : 1 ≤ x.a.c) :
    ∃ b t l w, Box.Data x b t l w := by
  have q : x.a.c ≠ 0 := by grind
  obtain ⟨b,v⟩ := inverse q
  obtain ⟨t,c,l,j⟩ := logs x q
  refine ⟨b,t,l,-kappa x.a*b^2,Box.of_log v j r.flat ?_ (r.exponents a) (r.descent a j)⟩
  unfold Box.Spread
  have e : x.a.c^2*b^2 = 1 := by grind
  grind

end Jones.Arborescent.Raw
