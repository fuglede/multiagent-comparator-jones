import Proofs.ConwayRawNode

/-!
Combinatorial Conway reductions. These rules use only the integral
slopes of subexpressions, never curvature, levels or jet data.

A Basic expression reduces to a rational box. A Clear derivation
reduces a rational closure to the unit two-box base case. Integral
slots are absorbed, infinite slots split a connected sum. The
interpretation of these rules as ambient isotopies is separate.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

open Tree Connector

mutual
  inductive Basic : Expr → Prop
    | flat : Basic .flat
    | turn {x} : Basic x → Basic (.turn x)
    | down {x} : Basic x → Basic (.down x)
    | back {x} : Basic x → Basic (.back x)
    | absorb {x y : Expr} : Basic x → Basic y → (x.vec.q.natAbs = 1 ∨ y.vec.q.natAbs = 1) →
        Basic (.sum x y)
    | leftEnd {x y : Expr} {z : V} : Basic x → x.vec.q = 0 → z.q = 0 → Clear y z → Basic (.sum x y)
    | rightEnd {x y : Expr} {z : V} : Basic y → y.vec.q = 0 → z.q = 0 → Clear x z → Basic (.sum x y)
  inductive Clear : Expr → V → Prop
    | close {x : Expr} {a : V} : Basic x → V.UnitVal (x.vec.pair a) → Clear x a
    | turn {x : Expr} {a : V} : Clear x (M.turn.act a) → Clear (.turn x) a
    | down {x : Expr} {a : V} : Clear x (a.shift 1) → Clear (.down x) a
    | back {x : Expr} {a : V} : Clear x (a.shift (-1)) → Clear (.back x) a
    | left {x y : Expr} {a : V} : Basic x → (a.q.natAbs = 1 ∨ x.vec.q.natAbs = 1) →
        Clear y (x.vec.sum a) → Clear (.sum x y) a
    | right {x y : Expr} {a : V} : Basic y → (a.q.natAbs = 1 ∨ y.vec.q.natAbs = 1) →
        Clear x (y.vec.sum a) → Clear (.sum x y) a
    | split {x y : Expr} {a : V} : a.q = 0 → Clear x (y.vec.sum a) → Clear y (x.vec.sum a) →
        Clear (.sum x y) a
end

variable {v : Vertex} {i j : Int}

theorem square_nat {m n : Int} (a : 0 ≤ m) (e : (m:Rat)^2 = (n:Rat)^2) :
    m = (n.natAbs:Int) := by
  have t : m^2 = n^2 := by
    apply Rat.intCast_inj.mp; simpa using e
  have g : (m-n)*(m+n) = 0 := by grind
  have := Int.mul_eq_zero.mp g
  omega

theorem outgoing (v : Vertex) (p : v.Valid) (a : 0 ≤ i) (b : 0 ≤ j) :
    0 ≤ v.out i j ∧ (v.out i j = 0 →
      (i = 0 ∧ j = 0 ∧ (v.b = 1 ∨ v.c = 1)) ∨
      (i = 0 ∧ v.b = 0) ∨ (j = 0 ∧ v.c = 0)) := by
  have t := (Vertex.nonneg p).2.1
  have u := Int.mul_nonneg (show 0 ≤ v.c^2 by have := Int.mul_nonneg p.hc p.hc; grind) a
  have w := Int.mul_nonneg (show 0 ≤ v.b^2 by have := Int.mul_nonneg p.hb p.hb; grind) b
  unfold Vertex.out
  refine ⟨by omega,fun e => ?_⟩
  have x := Int.mul_eq_zero.mp (show v.c^2*i = 0 by omega)
  have y := Int.mul_eq_zero.mp (show v.b^2*j = 0 by omega)
  have r : v.b ≤ 1 ∨ v.c ≤ 1 := by
    by_cases h : 2 ≤ v.b ∧ 2 ≤ v.c
    · have := Vertex.two _ _ _ h.1 h.2 p.hA
      omega
    omega
  have d : v.b^2 = 0 → v.b = 0 := by
    intro m; have := Int.mul_eq_zero.mp (show v.b*v.b=0 by grind); omega
  have f : v.c^2 = 0 → v.c = 0 := by
    intro m; have := Int.mul_eq_zero.mp (show v.c*v.c=0 by grind); omega
  have := p.zero
  have := p.hc
  have := p.hb
  omega

theorem no_paths (p : v.Valid) (a : 0 ≤ i) (b : 0 ≤ j)
    (u : v.k = 0) (t : v.across i j = 0) :
    v.a = 0 ∨ (i = 0 ∧ (v.a = 1 ∨ v.b = 1)) ∨ (j = 0 ∧ (v.a = 1 ∨ v.c = 1)) := by
  obtain ⟨l,_,s,r⟩ := Vertex.nonneg p
  have m := Int.mul_nonneg s a
  have n := Int.mul_nonneg r b
  have o := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg p.ha p.ha) a) b
  have w : 0 ≤ v.a^2*i*j := by grind
  unfold Vertex.across at t
  have h := Int.mul_eq_zero.mp (show v.B*i=0 by omega)
  have g := Int.mul_eq_zero.mp (show v.C*j=0 by omega)
  have e : v.a = 0 ∨ i = 0 ∨ j = 0 := by
    have := Int.mul_eq_zero.mp (show v.a*v.a*i*j = 0 by grind)
    rcases this with H | H
    · rcases Int.mul_eq_zero.mp H with H | H
      · have := Int.mul_eq_zero.mp H; omega
      · omega
    · omega
  have m1 : 2 ≤ v.a → 2 ≤ v.c → 1 ≤ v.B :=
    fun h j => (Vertex.two _ _ _ j h p.hB).1
  have m2 : 2 ≤ v.a → 2 ≤ v.b → 1 ≤ v.C :=
    fun h j => (Vertex.two _ _ _ h j p.hC).1
  have m3 : 2 ≤ v.a → 2 ≤ v.b → 2 ≤ v.c → 1 ≤ v.l :=
    fun h j k => (Vertex.three p h j k).1
  have := p.low
  have := p.zero
  have := p.ha
  have := p.hb
  have := p.hc
  omega

theorem local_gap (h : v.Valid) : v.k = 0 ∨ 48 ≤ v.k := by
  have := h.low
  have := h.high
  omega

end Jones.Arborescent.Raw
