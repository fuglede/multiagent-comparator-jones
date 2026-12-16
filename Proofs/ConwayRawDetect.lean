import Proofs.ConwayReduction

/-!
Run the two integer recursions on the *original* input. They use
neither jets nor rational replacements. No reducedness is needed.
The evaluation theorem relates this independent path count to the
bracket of the whole expression, and produces reductions at zero.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

open Tree Connector

def Expr.index : Expr → Int
  | .flat => 0
  | .turn d | .back d | .down d => d.index
  | .sum x y =>
    (label 0 (orient x.vec).q (orient y.vec).q 0).out x.index y.index

def Expr.level : Expr → V → Int
  | .flat, _ => 0
  | .turn d, a => d.level (M.turn.act a)
  | .down d, a => d.level (a.shift 1)
  | .back d, a => d.level (a.shift (-1))
  | .sum x y, a =>
    let v := label (orient a).q (orient x.vec).q (orient y.vec).q 0
    v.l + x.level (y.vec.sum a) + y.level (x.vec.sum a) + v.across x.index y.index

structure Evaluated (d : Expr) (a : V) (z : C) (k : Int) : Prop where
  idx : Index d.col d.index
  cur : (k:Rat) = K d.col z
  nonneg : 0 ≤ d.index
  low : 48*d.level a ≤ k
  high : k ≤ 288*d.level a
  basic : k = 0 → d.index = 0 → Basic d
  clear : k = 0 → Clear d a

variable {a : V} {x y : Expr} {z d e : C} {k l : Int}

theorem Matches.atCol {x y : C} (h : Matches x y) (i : At x a) : At y a :=
  ⟨h.1.symm.trans i.1,h.2.symm.trans i.2⟩

theorem Evaluated.gap (h : Evaluated x a z k) : k = 0 ∨ 48 ≤ k := by
  have := h.low
  have := h.high
  omega

theorem integral_sign (b : V) : (orient b).q = (b.q.natAbs:Int) :=
  square_nat (orientation b).1 (orientation b).2.2

theorem zero_reduces {v : Vertex} (p : v.Valid)
    (A : v.a = (a.q.natAbs:Int)) (B : v.b = (x.vec.q.natAbs:Int))
    (C' : v.c = (y.vec.q.natAbs:Int))
    (L : Evaluated x (y.vec.sum a) d k) (R : Evaluated y (x.vec.sum a) e l)
    (h : v.k+k+l+288*v.across x.index y.index = 0) :
    (v.out x.index y.index = 0 → Basic (.sum x y)) ∧ Clear (.sum x y) a := by
  have m := L.gap
  have n := R.gap
  have o := local_gap p
  have t := Vertex.across_nonneg p L.nonneg R.nonneg
  have h1 : k = 0 := by omega
  have h2 : l = 0 := by omega
  have z1 := L.clear h1
  have z2 := R.clear h2
  constructor
  · intro j
    rcases (outgoing v p L.nonneg R.nonneg).2 j with ⟨i,r,_⟩|⟨i,r⟩|⟨i,r⟩
    · exact .absorb (L.basic h1 i) (R.basic h2 r) (by omega)
    · have eq : x.vec.q = 0 := by omega
      exact .leftEnd (L.basic h1 i) eq (by simp [V.sum,eq]) z2
    · have eq : y.vec.q = 0 := by omega
      exact .rightEnd (R.basic h2 i) eq (by simp [V.sum,eq]) z1
  · rcases no_paths p L.nonneg R.nonneg (by omega) (by omega) with i|⟨i,r⟩|⟨i,r⟩
    · exact .split (by omega) z1 z2
    · exact .left (L.basic h1 i) (by omega) z2
    · exact .right (R.basic h2 i) (by omega) z1

theorem combine (r : Rational z) (p : At z a) (h : Det (join x.col y.col) z)
    (rd : Rational d) (re : Rational e)
    (md : Matches (join y.col z) d) (me : Matches (join x.col z) e)
    (L : Evaluated x (y.vec.sum a) d k) (R : Evaluated y (x.vec.sum a) e l) :
    ∃ n, Evaluated (.sum x y) a z n := by
  have right : Det y.col (join x.col z) := by rw [add_comm]; exact h.turn.turn.symm
  obtain ⟨b,rb,ub⟩ := cap_exists x.lattice (y.lattice.sum r.lattice) h.turn.symm
  obtain ⟨c,rc,wc⟩ := cap_exists y.lattice (x.lattice.sum r.lattice) right
  obtain ⟨m,u⟩ := local_score rb rc r ((ub.sum wc).det (Matches.same _) h)
    p (ub.atCol x.atVec) (wc.atCol y.atVec)
  let v := label (orient a).q (orient x.vec).q (orient y.vec).q m
  have ok : v.Valid := u.ok.valid
  obtain ⟨idx,cur⟩ := node_score h r rb rc ub wc rd re md me u L.idx R.idx L.cur R.cur
  have w := @zero_reduces a x y d e k l v ok (integral_sign _) (integral_sign _)
    (integral_sign _) L R
  refine ⟨v.k+k+l+288*v.across x.index y.index,idx,cur,
    (outgoing v ok L.nonneg R.nonneg).1,?_,?_,fun g => (w g).1,fun g => (w g).2⟩
  · change 48*(v.l+x.level (y.vec.sum a)+y.level (x.vec.sum a)+v.across x.index y.index) ≤ _
    have := ok.low
    have := L.low
    have := R.low
    have := Vertex.across_nonneg ok L.nonneg R.nonneg
    omega
  · change _ ≤ 288*(v.l+x.level (y.vec.sum a)+y.level (x.vec.sum a)+v.across x.index y.index)
    have := ok.high
    have := L.high
    have := R.high
    omega

theorem evaluate (x : Expr) (r : Rational z) (p : At z a) (h : Det x.col z) :
    ∃ k, Evaluated x a z k := by
  induction x generalizing z a with
  | flat =>
    exact ⟨0,by unfold Index; decide +kernel,by change (0:Rat) = K H z; rw [K_H r h],
      by decide,by simp [Expr.level],by simp [Expr.level],fun _ _ => .flat,
      fun _ => .close .flat ((Expr.flat.atVec.unit p).mp h)⟩
  | turn x ih =>
    have t : At (S z) (M.turn.act a) := by simp only [At,S,rotate,neg,M.act,M.turn] at p ⊢; grind
    have e : Det x.col (S z) := by
      unfold Det at h ⊢
      rw [← pair_S]
      exact h
    obtain ⟨k,w⟩ := ih r.rot t e
    refine ⟨k,?_,?_,w.nonneg,w.low,w.high,fun g j => .turn (w.basic g j),
      fun g => .turn (w.clear g)⟩
    · simp only [Expr.col,Expr.index,Index,S,f_rotate]
      exact w.idx
    · rw [w.cur,Expr.col,K,K,pair_S]
  | down x ih =>
    have t : At (D z) (a.shift 1) := by simp only [At,D,twist,mul,add,V.shift] at p ⊢; grind
    have e : Det x.col (D z) := by
      unfold Det at h ⊢
      rw [← pair_D]
      exact h
    obtain ⟨k,w⟩ := ih r.down t e
    refine ⟨k,?_,?_,w.nonneg,w.low,w.high,fun g j => .down (w.basic g j),
      fun g => .down (w.clear g)⟩
    · simp only [Expr.col,Expr.index,Index,f_D]
      exact w.idx
    · rw [w.cur,Expr.col,K,K,pair_D]
  | back x ih =>
    have t : At (B z) (a.shift (-1)) := by simp only [At,B,Exceptional.inverseTwist,mul,neg,add,V.shift] at p ⊢; grind
    have e : Det x.col (B z) := by
      unfold Det at h ⊢
      rw [← pair_B]
      exact h
    obtain ⟨k,w⟩ := ih r.back t e
    refine ⟨k,?_,?_,w.nonneg,w.low,w.high,fun g j => .back (w.basic g j),
      fun g => .back (w.clear g)⟩
    · simp only [Expr.col,Expr.index,Index,f_B]
      exact w.idx
    · rw [w.cur,Expr.col,K,K,pair_B]
  | sum x y ix iy =>
    change Det (join x.col y.col) z at h
    have right : Det y.col (join x.col z) := by rw [add_comm]; exact h.turn.turn.symm
    obtain ⟨d,rd,md⟩ := cap_exists (y.lattice.sum r.lattice) x.lattice h.turn
    obtain ⟨e,re,me⟩ := cap_exists (x.lattice.sum r.lattice) y.lattice right.symm
    obtain ⟨k,L⟩ := ix rd (md.atCol (y.atVec.sum p)) ((Matches.same _).det md h.turn.symm)
    obtain ⟨l,R⟩ := iy re (me.atCol (x.atVec.sum p)) ((Matches.same _).det me right)
    exact combine r p h rd re md me L R

/-- Raw determinant-one expressions with any rational closure. -/
theorem comparison (x z : Expr) (r : z.box) (h : Det x.col z.col) :
    ∃ k : Int, (k:Rat) = K x.col z.col ∧ 0 ≤ x.level z.vec ∧
      48*x.level z.vec ≤ k ∧ k ≤ 288*x.level z.vec ∧ (k < 48 → Clear x z.vec) := by
  obtain ⟨k,w⟩ := evaluate x (Expr.rational r) z.atVec h
  have := w.low
  have := w.high
  exact ⟨k,w.cur,by omega,w.low,w.high,fun t => w.clear (by omega)⟩

theorem detection (x z : Expr) (r : z.box) (h : Det x.col z.col) (u : K x.col z.col < 48) :
    Clear x z.vec := by
  obtain ⟨k,e,_,_,_,q⟩ := comparison x z r h
  apply q
  rw [← e] at u
  exact Rat.intCast_lt_intCast.mp (by simpa using u)

end Jones.Arborescent.Raw
