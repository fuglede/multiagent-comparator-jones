import Proofs.ConwayAssembly

/-!
# Stability for the sharp equalities

Deleting only isolated extremal components leaves a presentation of
bounded cost in terms of either deficit. An extremal vertex within a
larger tree remains in place. Its loss is paid for by its pair factor.
-/
namespace Jones.Arborescent.Stability
open Lean.Grind Tree Connector
open Tree.Vertex

private theorem strengthened {v : Vertex} (h : Witness v) :
    56*v.l ≤ v.k+8*v.A := by
  have t := h.valid
  have := (nonneg t).2.1
  rcases h.2.gap with g|⟨a,b⟩
  · omega
  have pair := t.hA
  have level := t.level
  have u : 24*v.l = (v.a^2-1)*v.A := by grind
  have nz : v.A ≠ 0 := by intro e; rw [e] at u; omega
  omega

/-- Only a zero denominator can stop an incoming index from
propagating. In that case the path between the children pays for it. -/
theorem propagate {v : Vertex} (h : v.Valid) {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ex : x = 0 → 2 ≤ v.b) (ey : y = 0 → 2 ≤ v.c) :
    v.A+x+y ≤ v.out x y + 2*v.across x y := by
  have cr := across_nonneg h hx hy
  have b := h.hb
  have c := h.hc
  have z := h.zero
  have t := nonneg h
  by_cases a : 1 ≤ v.b ∧ 1 ≤ v.c
  · have := sq _ 1 a.1 (by decide)
    have := sq _ 1 a.2 (by decide)
    have := coupled (show 1 ≤ v.c^2 by omega) hx
    have := coupled (show 1 ≤ v.b^2 by omega) hy
    unfold out; omega
  have p := coupled (show 1 ≤ x by omega) hy
  have q := coupled (show 1 ≤ y by omega) hx
  rw [Int.mul_comm y x] at q
  have := Int.mul_nonneg t.2.2.1 hx
  have := Int.mul_nonneg t.2.2.2 hy
  rcases (show v.a = 1 ∧ v.b = 0 ∧ v.c = 1 ∨ v.a = 1 ∧ v.b = 1 ∧ v.c = 0 by omega)
    with ⟨i,j,k⟩|⟨i,j,k⟩ <;> simp [out,across,i,j,k] <;> omega

def Strong (b : Branch) : Prop :=
  let s := b.tally
  4*s.cost+240*s.level ≤ 5*s.curvature+2*reserve b.index+40*b.index ∧
  28*s.cost ≤ 5*s.curvature+14*reserve b.index+40*b.index

theorem branch (b : Branch) (h : branchData b) : Strong b := by
  induction b with
  | leaf => simp [Strong,Branch.tally,Branch.index,reserve,Score.zero]
  | node v x y i j =>
    obtain ⟨w,a,b,s,t⟩ := h
    obtain ⟨hx,nx,_⟩ := x.budget (branch_valid _ a)
    obtain ⟨hy,ny,_⟩ := y.budget (branch_valid _ b)
    have ex := fun e => s (nx e)
    have ey := fun e => t (ny e)
    obtain ⟨p,d⟩ := step w.valid hx hy ex ey
    have := across_nonneg w.valid hx hy
    have := strengthened w
    have := propagate w.valid hx hy ex ey
    have u := i a
    have r := j b
    have m : reserve (v.out x.index y.index) = 30*v.out x.index y.index-6 := by
      unfold reserve; rw [ite_eq_right (by omega)]
    simp only [Strong,Branch.tally,Branch.index,Score.add,Score.paths,m] at u r ⊢
    omega

def Stable (s : Score) :=
  4*s.cost + 240*s.level ≤ 5*s.curvature ∧ 28*s.cost ≤ 5*s.curvature

theorem split {x y : Branch} (a : branchData x) (b : branchData y)
    (p : x.proper) (q : y.proper) : Stable (x.close y) := by
  obtain ⟨hx,nx,_⟩ := x.budget (branch_valid _ a)
  obtain ⟨hy,ny,_⟩ := y.budget (branch_valid _ b)
  have f : x.index ≠ 0 := by intro e; rw [nx e] at p; exact p
  have g : y.index ≠ 0 := by intro e; rw [ny e] at q; exact q
  have := coupled (show 1 ≤ x.index by omega) hy
  have t := coupled (show 1 ≤ y.index by omega) hx
  rw [Int.mul_comm y.index] at t
  have i := branch x a
  have j := branch y b
  simp only [Strong,reserve,ite_eq_right f,ite_eq_right g] at i j
  simp only [Stable,Branch.close,Score.paths,Score.add]
  omega

/-- Only whole summands are removed, never vertices inside a split. -/
def strip : Presentation → Presentation
  | .empty => .empty
  | .single v => if v.l = 1 ∧ v.k = 48 then .empty else .single v
  | .split x y => .split x y
  | .sum x y => .sum (strip x) (strip y)

def Remainder (u : Presentation) : Prop :=
  let v := strip u
  Evidence v ∧ Stable v.score ∧
  u.score.curvature - 48*u.score.level = v.score.curvature - 48*v.score.level ∧
  5*u.score.curvature - 24*u.score.cost = 5*v.score.curvature - 24*v.score.cost

theorem remainder (u : Presentation) (h : Evidence u) : Remainder u := by
  induction u with
  | empty => simp [Remainder,strip,Presentation.score,Score.zero,Evidence,Stable]
  | single v =>
    obtain ⟨w,a,b,c⟩ := h
    have := (isolated w.valid a b c).2
    by_cases z : v.l = 1 ∧ v.k = 48
    · have := pin w.valid a b c z.1
      unfold Poincare at this
      simp only [Remainder,strip,ite_eq_left z,Evidence,Stable,Presentation.score,Score.zero]
      refine ⟨trivial,?_⟩
      omega
    · have := w.2.gap
      simp only [Remainder,strip,ite_eq_right z]
      exact ⟨⟨w,a,b,c⟩,by simp only [Stable,Presentation.score]; omega,trivial,trivial⟩
  | split x y =>
    exact ⟨h,split h.1 h.2.1 h.2.2.1 h.2.2.2,rfl,rfl⟩
  | sum x y i j =>
    have a := i h.1
    have b := j h.2
    refine ⟨⟨a.1,b.1⟩,?_⟩
    simp only [Remainder,Stable] at a b
    simp only [Stable,strip,Presentation.score,Score.add]
    omega

open Assembly

def reduce : {x : Presentation} → Picture x → Picture (strip x)
  | _, .empty => .empty
  | _, @Picture.single v f a b c => by
    rw [strip]
    split
    · exact .empty
    · exact .single f a b c
  | _, .split p g q => .split p g q
  | _, .sum p q => .sum (reduce p) (reduce q)

/-- c is any upper-bounded numerical surrogate for the minimum crossing
number of the original knot. d counts actual words in the remainder.
No additivity assumption on minimum crossing number is required. -/
theorem deficits (s t : V) {x : Presentation} (p : Picture x)
    (c : Int) (upper : c ≤ x.score.cost) :
    ∃ d, (reduce p).Words s t d ∧
      4*d ≤ 5*(x.score.curvature - 48*x.score.level) ∧
      4*d ≤ 5*x.score.curvature - 24*c := by
  have r := remainder x (p.draw s t).1
  obtain ⟨d,w,b⟩ := ((reduce p).draw s t).2
  simp only [Remainder,Stable] at r
  exact ⟨d,w,by omega,by omega⟩

end Jones.Arborescent.Stability
