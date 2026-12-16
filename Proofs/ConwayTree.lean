import Proofs.ConwayVertex

/-!
# An inductive crossing bound for reduced trivalent trees

This proof never distributes the same path to multiple internal vertices.
At a rooted branch we retain a reserve of 30m-6 for twice the cost, where
m is the incoming index in units of twelve. The last gluing absorbs both
reserves. The two numerical invariants accumulate by the two splice laws.
-/
namespace Jones.Arborescent.Tree
open Lean.Grind

structure Score where
  cost : Int
  level : Int
  curvature : Int
deriving Repr

namespace Score

def zero : Score := ⟨0,0,0⟩
def add (x y : Score) : Score :=
  ⟨x.cost+y.cost, x.level+y.level, x.curvature+y.curvature⟩
def paths (x : Score) (n : Int) : Score :=
  ⟨x.cost, x.level+n, x.curvature+288*n⟩
def Bounds (s : Score) : Prop :=
  0 ≤ s.level ∧ 48*s.level ≤ s.curvature ∧ s.curvature ≤ 288*s.level
theorem join {x y : Score} (a : x.Bounds) (b : y.Bounds) : (x.add y).Bounds := by
  simp only [Bounds,add] at *; omega
theorem more {x : Score} (a : x.Bounds) {n : Int} (hn : 0 ≤ n) : (x.paths n).Bounds := by
  simp only [Bounds,paths] at *; omega
end Score

inductive Branch
  | leaf
  | node (v : Vertex) (left right : Branch)
deriving Repr

namespace Branch
open Vertex
def index : Branch → Int
  | leaf => 0
  | node v x y => v.out x.index y.index
def tally : Branch → Score
  | leaf => .zero
  | node v x y =>
    let localScore : Score := ⟨v.cost x.index y.index,v.l,v.k⟩
    ((localScore.add x.tally).add y.tally).paths (v.across x.index y.index)
def valid : Branch → Prop
  | leaf => True
  | node v x y =>
    v.Valid ∧ x.valid ∧ y.valid ∧ (x = leaf → 2 ≤ v.b) ∧ (y = leaf → 2 ≤ v.c)
def proper : Branch → Prop
  | leaf => False
  | node .. => True

/-- The factor 63 is for crossing cost scaled by two. -/
def Budget (x : Branch) : Prop :=
  0 ≤ x.index ∧ (x.index = 0 → x = leaf) ∧ x.tally.Bounds ∧
  2*x.tally.cost ≤ 63*x.tally.level + reserve x.index ∧
  48*x.tally.cost ≤ 10*x.tally.curvature + 24*reserve x.index

theorem budget (x : Branch) (h : x.valid) : x.Budget := by
  induction x with
  | leaf =>
    simp [Budget,index,tally,Score.zero,Score.Bounds,reserve]
  | node v a b ia ib =>
    simp only [valid] at h
    obtain ⟨hv,va,vb,ea,eb⟩ := h
    obtain ⟨xa,na,ba,ca,ka⟩ := ia va
    obtain ⟨xb,nb,bb,cb,kb⟩ := ib vb
    obtain ⟨pos,stepCost⟩ := step hv xa xb (fun e => ea (na e)) (fun e => eb (nb e))
    have cr := across_nonneg hv xa xb
    let s : Score := ⟨v.cost a.index b.index,v.l,v.k⟩
    have sb : s.Bounds := ⟨(nonneg hv).1,hv.low,hv.high⟩
    have bound := Score.more (Score.join (Score.join sb ba) bb) cr
    have hl := (nonneg hv).1
    have low := hv.low
    refine ⟨by rw [index]; omega, by rw [index]; intro; omega, bound, ?_, ?_⟩
    all_goals
      simp only [tally,Score.add,Score.paths,index]
      rw [show reserve (v.out a.index b.index) = 30*v.out a.index b.index-6 by
        unfold reserve; rw [ite_eq_right (by omega)]]
      omega

/-- Close at an internal edge. Each endpoint has already paid for its
own half of the shortened word. Only paths across the cut remain. -/
def close (x y : Branch) := (x.tally.add y.tally).paths (x.index*y.index)

theorem internal (x y : Branch) (a : x.valid) (b : y.valid) (p : x.proper) (q : y.proper) :
    let s := close x y
    1 ≤ s.level ∧ 48*s.level < s.curvature ∧ s.curvature ≤ 288*s.level ∧
    2*s.cost ≤ 63*s.level ∧ 24*s.cost < 5*s.curvature := by
  obtain ⟨xa,na,ba,ca,ka⟩ := x.budget a
  obtain ⟨xb,nb,bb,cb,kb⟩ := y.budget b
  have i : x.index ≠ 0 := by
    intro e; rw [na e] at p; exact p
  have j : y.index ≠ 0 := by
    intro e; rw [nb e] at q; exact q
  have t := coupled (show 1 ≤ x.index by omega) xb
  have u := coupled (show 1 ≤ y.index by omega) xa
  rw [Int.mul_comm y.index x.index] at u
  simp only [reserve,ite_eq_right i,ite_eq_right j] at ca cb ka kb
  simp only [Score.Bounds] at ba bb
  simp only [close,Score.add,Score.paths]
  omega

end Branch

/-- Each component either consists of one vertex with three rational
leaves or is displayed with a chosen internal edge. The empty presentation
is the unknot, and sums record the reductions at infinite leaves. -/
inductive Presentation
  | empty
  | single (v : Vertex)
  | split (x y : Branch)
  | sum (x y : Presentation)
namespace Presentation

def valid : Presentation → Prop
  | empty => True
  | single v => v.Valid ∧ 2 ≤ v.a ∧ 2 ≤ v.b ∧ 2 ≤ v.c
  | split x y => x.valid ∧ y.valid ∧ x.proper ∧ y.proper
  | sum x y => x.valid ∧ y.valid
def score : Presentation → Score
  | empty => .zero
  | single v => ⟨v.a+v.b+v.c,v.l,v.k⟩
  | split x y => x.close y
  | sum x y => x.score.add y.score
def trivial : Presentation → Prop
  | empty => True
  | single _ | split .. => False
  | sum x y => x.trivial ∧ y.trivial
def extremal : Presentation → Prop
  | empty => True
  | single v => v.k = 48*v.l
  | split .. => False
  | sum x y => x.extremal ∧ y.extremal

/-- Numerical form of Theorems A and B and the complexity bound in C.
Validity requires the local data, including the rational triple estimate.
There is no bound on size or depth, and no global inequality is an input. -/
theorem bounds (t : Presentation) (h : t.valid) :
    let s := t.score
    s.Bounds ∧ 2*s.cost ≤ 63*s.level ∧ 24*s.cost ≤ 5*s.curvature ∧
    (s.level = 0 ↔ t.trivial) ∧ (s.curvature < 48 → t.trivial) ∧
    (s.curvature = 48*s.level ↔ t.extremal) ∧
    (24*s.cost = 5*s.curvature → t.extremal) := by
  induction t with
  | empty => simp [score,Score.Bounds,Score.zero,trivial,extremal]
  | single v =>
    obtain ⟨hv,ha,hb,hc⟩ := h
    have := Vertex.isolated hv ha hb hc
    have := hv.low
    have := hv.high
    simp only [score,Score.Bounds,trivial,extremal]; grind
  | split x y =>
    obtain ⟨ha,hb,p,q⟩ := h
    have := Branch.internal x y ha hb p q
    simp only [score,Score.Bounds,trivial,extremal]; grind
  | sum x y ia ib =>
    have a := ia h.1
    have b := ib h.2
    simp only [Score.Bounds] at a b
    simp only [score,Score.Bounds,Score.add,trivial,extremal]
    grind

end Presentation
end Jones.Arborescent.Tree
