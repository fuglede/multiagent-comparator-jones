import Proofs.ConwayMoves
import Proofs.ConwayCoefficients

/-!
Derive an explicit reduction to the crossingless circle. In particular
there is no rational-unknot rule, projective slope rule or determinant
test in the target calculus. The moves are on expressions, and the
passage from them to ambient isotopies is a separate question.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Moves

open Tree Assembly

inductive Circle : Expr → Expr → Prop
  | round : Circle O Vt
  | cap {x y z} : Move y z → Circle x z → Circle x y
  | root {x y a b} : Root x y a b → Circle a b → Circle x y
  | neutral {x y} : Circle x y → Circle (.sum x y) O
  | slide (b : Bool) {x y z} :
      Circle (.sum (step b x) y) z → Circle (.sum x y) (step b z)
  | split {x y} : Circle x Vt → Circle y Vt → Circle (.sum x y) Vt

variable {x y z d : Expr} {n : Int} {t : Presentation} {p : Picture t} {ρ : Marks}

theorem Circle.sym (h : Circle x y) : Circle y x := .root .swap h
theorem Circle.change (e : Move x z) (h : Circle z y) : Circle x y := (Circle.cap e h.sym).sym

theorem Circle.twist (b : Bool) (h : Circle x Vt) : Circle (step b x) Vt := by
  cases b
  · exact .root .down (.cap (.curl false) h)
  · exact .root .back (.cap (.curl true) h)

theorem unwind (w : Wind n x d) (h : Circle d Vt) : Circle x Vt := by
  induction w with
  | start => exact h
  | down _ i => exact i (.change (Move.cancel true _).sym (h.twist true))
  | back _ i => exact i (.change (Move.cancel false _).sym (h.twist false))

theorem wind_vec (w : Wind n x d) (u : x.box) :
    d.box ∧ d.vec = x.vec.shift n := by
  induction w with
  | start => exact ⟨u,by apply V.eq <;> simp [V.shift]⟩
  | down _ i | back _ i =>
    refine ⟨(i u).1,?_⟩
    rw [Expr.vec,(i u).2]
    apply V.eq <;> simp only [V.shift] <;> grind

theorem integer (h : x.box) (j : V.UnitVal x.vec.q) : Circle x Vt := by
  obtain ⟨_,_,p⟩ := powers (-(x.vec.p*x.vec.q))
  obtain ⟨d,w,_⟩ := p.wind x
  obtain ⟨u,v⟩ := wind_vec w h
  have t : d.vec.p = 0 := by
    rw [v]
    simp only [V.shift]
    rcases j with e|e <;> rw [e] <;> grind
  exact unwind w (.change ((axes u).1 t) .round)

theorem two (u : x.box) (v : y.box) (e : V.UnitVal (x.vec.pair y.vec)) : Circle x y := by
  induction x generalizing y with
  | flat =>
    have h : V.UnitVal (Expr.turn y).vec.q := by
      simpa [Expr.vec,M.act,M.turn,V.pair] using e
    exact (Circle.change (Move.half v).sym (.root .turn (integer v h))).sym
  | sum _ _ _ _ => exact False.elim u
  | turn x i =>
    apply Circle.root .turn
    apply i (y:=.turn y) u v
    unfold V.UnitVal at *
    simp only [Expr.vec,V.pair,M.act,M.turn] at *
    grind
  | down x i =>
    apply Circle.root .down
    apply i (y:=.down y) u v
    unfold V.UnitVal at *
    simp only [Expr.vec,V.pair,V.shift] at *
    grind
  | back x i =>
    apply Circle.root .back
    apply i (y:=.back y) u v
    unfold V.UnitVal at *
    simp only [Expr.vec,V.pair,V.shift] at *
    grind

inductive Row : Int → Expr → Expr → Prop
  | start {e} : Row 0 e e
  | down {k a b} : Row k (.down a) b → Row (k+1) a b
  | back {k a b} : Row k (.back a) b → Row (k-1) a b

theorem append (r : Row n x d) : Row (n+1) x (.down d) ∧ Row (n-1) x (.back d) := by
  induction r with
  | start => exact ⟨.down .start,.back .start⟩
  | @down n x d _ i =>
    rw [show n+1-1=n-1+1 by omega]
    exact ⟨.down i.1,.down i.2⟩
  | @back n x d _ i =>
    rw [show n-1+1=n+1-1 by omega]
    exact ⟨.back i.1,.back i.2⟩

theorem row (w : Wind n x d) : Row n x d := by
  induction w with
  | start => exact .start
  | down _ i => exact (append i).1
  | back _ i => exact (append i).2

theorem reinsert (w : Row n x d) (u : z.box) (k : z.vec.p = n*z.vec.q)
    (h : Circle d y) : Circle (.sum x y) z := by
  induction w generalizing z with
  | start => exact .cap ((axes u).1 (by omega)) (.neutral h)
  | @down n x d _ i =>
    have v : (Expr.back z).vec.p = n*(Expr.back z).vec.q := by
      simp only [Expr.vec,V.shift]; grind
    exact .cap (Move.cancel false _).sym (.slide false (i (z:=.back z) u v h))
  | @back n x d _ i =>
    have v : (Expr.down z).vec.p = n*(Expr.down z).vec.q := by
      simp only [Expr.vec,V.shift]; grind
    exact .cap (Move.cancel true _).sym (.slide true (i (z:=.down z) u v h))

theorem from_trace (r : Trace ρ x y p) (e : t.trivial) : Circle x y := by
  induction r with
  | root r _ i => exact .root r (i e)
  | @wind _ x y z d _ _ u l w _ i =>
    have k : z.vec.p = z.vec.p*z.vec.q*z.vec.q := by
      have t : z.vec.q = 1 ∨ z.vec.q = -1 := by omega
      rcases t with g|g <;> rw [g] <;> grind
    exact reinsert (row w) u k (i e)
  | split u l _ _ i j =>
    have g : Move Vt infBox := (Move.half (x:=Vt) trivial).sym
    exact .cap ((axes u).2 l) (.split (.cap g (i e.1)) (.cap g (j e.2)))
  | base a b c => exact two a b c
  | triple | edge => exact False.elim e

theorem below {v : Laurent.Poly} {w : Int} (r : Laurent.Represents x y w v)
    (u : V.UnitVal (Laurent.value v)) (h : Laurent.curvature v < 48) : Circle x y := by
  obtain ⟨b,p,t,e⟩ := assemble x y (fun _ => ⟨0,0⟩) (r.det u)
  have f := Rat.intCast_inj.mp (e.trans r.invariants.2)
  exact from_trace t ((Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.2.2.1 (by omega))

theorem jones_one (x y : Expr) (w : Int)
    (h : ∀ n : Int, Laurent.coeff (Laurent.jones x y w) n = if n = 0 then 1 else 0) :
    Circle x y := by
  have r : Laurent.Represents x y w [(1,0)] := by
    intro n; rw [h]; simp [Laurent.coeff,Laurent.substitute,Laurent.weight,eq_comm]
  exact below r (by unfold V.UnitVal; decide) (by decide)

end Moves
end Jones.Arborescent.Raw
