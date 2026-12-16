import Proofs.ConwayRawTriple

/-!
Input syntax with no constraints on depths, denominator signs or reductions.
The bracket, integral columns and all rational replacements are derived.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

variable {x y : C} {a b : V}

inductive Expr
  | flat
  | turn (d : Expr)
  | down (d : Expr)
  | back (d : Expr)
  | sum (d e : Expr)
deriving Repr, DecidableEq

def Expr.col : Expr → C
  | .flat => H
  | .turn x => S x.col
  | .down x => D x.col
  | .back x => B x.col
  | .sum x y => join x.col y.col

def Expr.vec : Expr → V
  | .flat => ⟨1,0⟩
  | .turn x => M.turn.act x.vec
  | .down x => x.vec.shift 1
  | .back x => x.vec.shift (-1)
  | .sum x y => x.vec.sum y.vec

def Expr.cost : Expr → Nat
  | .flat => 0
  | .turn x => x.cost
  | .down x => x.cost+1
  | .back x => x.cost+1
  | .sum x y => x.cost+y.cost

theorem Expr.atVec (d : Expr) : At d.col d.vec := by
  induction d with
  | flat => constructor <;> decide +kernel
  | turn _ i => simp only [At,col,vec,S,rotate,neg,M.act,M.turn] at *; grind
  | down _ i => simp only [At,col,vec,D,twist,mul,add,V.shift] at *; grind
  | back _ i => simp only [At,col,vec,B,Exceptional.inverseTwist,mul,neg,add,V.shift] at *; grind
  | sum _ _ i j => exact i.sum j

theorem Expr.lattice (d : Expr) : Lattice d.col := by
  induction d with
  | flat => exact latH
  | turn _ i => exact i.rot
  | down _ i => exact i.down
  | back _ i => exact i.back
  | sum _ _ i j => exact i.sum j

def Expr.box : Expr → Prop
  | .flat => True
  | .turn d | .down d | .back d => d.box
  | .sum _ _ => False

theorem Expr.rational {d : Expr} (i : d.box) : Rational d.col := by
  induction d with
  | flat => exact rationalH
  | turn _ u => exact (u i).rot
  | down _ u => exact (u i).down
  | back _ u => exact (u i).back
  | sum _ _ _ _ => exact False.elim i

def applyWord : M.Word → Bool → Expr → Expr
  | .empty, _, x => x
  | .T, false, x => .down x
  | .T, true, x => .back x
  | .S, false, x => .turn x
  | .S, true, x => .turn (.turn (.turn x))
  | .rev w, r, x => applyWord w (!r) x
  | .cat u v, false, x => applyWord u false (applyWord v false x)
  | .cat u v, true, x => applyWord v true (applyWord u true x)

theorem word (w : M.Word) (r : Bool) (x : Expr) :
    (applyWord w r x).vec = (if r then w.val.inv else w.val).act x.vec ∧
    (applyWord w r x).cost = x.cost + w.cost ∧ (x.box → (applyWord w r x).box) := by
  induction w generalizing r x with
  | empty =>
    cases r <;> simp [applyWord,M.Word.val,M.one,M.inv,M.act,M.Word.cost]
  | S =>
    cases r <;> simp [applyWord,M.Word.val,M.turn,M.inv,M.act,M.Word.cost,
      Expr.vec,Expr.cost,Expr.box]
  | T =>
    cases r <;> simp [applyWord,M.Word.val,M.twist,M.inv,M.act,M.Word.cost,
      Expr.vec,V.shift,Expr.cost,Expr.box,Int.add_comm]
  | rev w ih =>
    cases r
    · exact ih true x
    · rw [M.Word.val,show w.val.inv.inv = w.val by
        apply M.eq <;> simp [M.inv]]
      exact ih false x
  | cat u v a b =>
    cases r
    · obtain ⟨j,k,l⟩ := b false x
      obtain ⟨p,q,m⟩ := a false (applyWord v false x)
      refine ⟨?_,?_,fun i => m (l i)⟩
      · rw [applyWord,p,j]
        apply V.eq <;> simp only [M.Word.val,M.mul,M.act,Bool.false_eq_true,ite_false] <;> grind
      · rw [applyWord,q,k,M.Word.cost]; omega
    · obtain ⟨j,k,l⟩ := a true x
      obtain ⟨p,q,m⟩ := b true (applyWord u true x)
      refine ⟨?_,?_,fun i => m (l i)⟩
      · rw [applyWord,p,j]
        apply V.eq <;> simp only [M.Word.val,M.mul,M.act,M.inv,ite_true] <;> grind
      · rw [applyWord,q,k,M.Word.cost]; omega

theorem realize (a b : V) (h : V.UnitVal (a.pair b)) :
    ∃ d : Expr, d.box ∧ d.vec = a := by
  let g : M := ⟨a.q,-b.q*(a.pair b),a.p,b.p*(a.pair b)⟩
  have j : g.det = 1 := by
    have e : a.pair b * a.pair b = 1 := by rcases h with t|t <;> rw [t] <;> decide
    simp only [g,M.det,V.pair] at e ⊢
    grind
  let k := g.a.natAbs + g.b.natAbs + g.c.natAbs + g.d.natAbs
  obtain ⟨w,r,_⟩ := M.short k g j (by unfold k M.Small; omega)
  obtain ⟨p,_,q⟩ := word w false .flat
  refine ⟨_,q trivial,?_⟩
  rw [p,r]
  simp [Expr.vec,M.act,g]

theorem replacement (i : Lattice x) (j : Lattice y) (h : Det x y) :
    ∃ d : Expr, d.box ∧ Matches x d.col := by
  obtain ⟨a,u⟩ := i.coords
  obtain ⟨b,v⟩ := j.coords
  obtain ⟨d,r,e⟩ := realize a b ((u.unit v).mp h)
  have f := d.atVec
  rw [e] at f
  exact ⟨d,r,u.1.trans f.1.symm,u.2.trans f.2.symm⟩

theorem cap_exists (i : Lattice x) (j : Lattice y) (h : Det x y) :
    ∃ z, Rational z ∧ Matches x z := by
  obtain ⟨d,r,e⟩ := replacement i j h
  exact ⟨_,Expr.rational r,e⟩

theorem Matches.same (x : C) : Matches x x := ⟨rfl,rfl⟩
theorem Matches.det {p q : C} (i : Matches x p) (j : Matches y q)
    (h : Det x y) : Det p q := by
  simp only [Matches,Det,pair,join,mul,add,shift,neg] at *
  grind
theorem Matches.sum {p q : C} (i : Matches x p) (j : Matches y q) :
    Matches (join x y) (join p q) := by
  simp only [Matches,join,mul,add,shift] at *
  grind
theorem Matches.flip (i : Matches x y) : Matches y x := ⟨i.1.symm,i.2.symm⟩
theorem Matches.chain {z : C} (i : Matches x y) (j : Matches y z) : Matches x z :=
  ⟨i.1.trans j.1,i.2.trans j.2⟩

end Jones.Arborescent.Raw
