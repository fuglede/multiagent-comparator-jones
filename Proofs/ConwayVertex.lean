/-!
# Local crossing costs on a reduced tree

The quantities A,B,C here are the three pair factors divided by 24
(the paper's B_{v,i} divided by 12). The units of the path count are
288, those of the outgoing index are 12. All bounds are integral.
-/
namespace Jones.Arborescent.Tree
open Lean.Grind

structure Vertex where
  a : Int
  b : Int
  c : Int
  A : Int
  B : Int
  C : Int
  l : Int
  k : Int
deriving Repr

namespace Vertex

/-- Arithmetic data at a cyclic rational cap. In the application these
equations and inequalities come from the determinant, divisibility
and the proper triple estimate. -/
structure Valid (v : Vertex) : Prop where
  ha : 0 ≤ v.a
  hb : 0 ≤ v.b
  hc : 0 ≤ v.c
  hA : 24*v.A = (v.b^2-1)*(v.c^2-1)
  hB : 24*v.B = (v.c^2-1)*(v.a^2-1)
  hC : 24*v.C = (v.a^2-1)*(v.b^2-1)
  level : 576*v.l = (v.a^2-1)*(v.b^2-1)*(v.c^2-1)
  zero : (v.a = 0 → v.b = 1 ∧ v.c = 1) ∧
         (v.b = 0 → v.c = 1 ∧ v.a = 1) ∧ (v.c = 0 → v.a = 1 ∧ v.b = 1)
  low : 48*v.l ≤ v.k
  high : v.k ≤ 288*v.l

theorem sq (a n : Int) (ha : n ≤ a) (hn : 0 ≤ n) : n^2 ≤ a^2 := by
  have := Int.mul_nonneg (show 0 ≤ a-n by omega) (show 0 ≤ a+n by omega)
  grind

/-- Two large coprime denominators give a positive source, and cover
both opposite products in the length estimate. -/
theorem two (b c w : Int) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hw : 24*w = (b^2-1)*(c^2-1)) :
    1 ≤ w ∧ b*c ≤ 6*w ∧ (w = 1 → b+c = 5) := by
  have pair (x y : Int) (hx : 2 ≤ x) (hy : 3 ≤ y)
      (e : 24*w = (x^2-1)*(y^2-1)) :
      1 ≤ w ∧ x*y ≤ 6*w ∧ (w = 1 → x+y = 5) := by
    have X := Int.mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ 2*x+1 by omega)
    have Y := Int.mul_nonneg (show 0 ≤ y-3 by omega) (show 0 ≤ 3*y+1 by omega)
    have h := Int.mul_le_mul_of_nonneg_right (show 3*x ≤ 2*(x^2-1) by grind)
      (show 0 ≤ 3*(y^2-1) by grind)
    have t := Int.mul_le_mul_of_nonneg_left (show 8*y ≤ 3*(y^2-1) by grind)
      (show 0 ≤ 3*x by omega)
    have bound : x*y ≤ 6*w := by grind
    have := Int.mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ y-3 by omega)
    grind
  by_cases t : 3 ≤ c
  · exact pair b c hb t hw
  by_cases u : 3 ≤ b
  · have := pair c b hc u (by grind)
    grind
  have e : b = 2 := by omega
  have f : c = 2 := by omega
  rw [e,f] at hw; omega

private theorem slot (a b c A l : Int) (ha : 2 ≤ a) (hA : 1 ≤ A)
    (h : 24*l = (a^2-1)*A) (sum : A = 1 → b+c = 5) :
    1 ≤ l ∧ (3*a ≤ 10*l ∨ a+b+c ≤ 10*l) := by
  have hs : 4 ≤ a^2 := by have := sq a 2 ha (by decide); grind
  have pos := Int.mul_le_mul_of_nonneg_left hA (show 0 ≤ a^2-1 by omega)
  have pl : 1 ≤ l := by grind
  refine ⟨pl,?_⟩
  by_cases u : A = 1
  · right
    have := sum u
    by_cases v : 5 ≤ a
    · have := Int.mul_nonneg (show 0 ≤ a-5 by omega) (show 0 ≤ 5*a+13 by omega)
      grind
    · omega
  · left
    by_cases v : 4 ≤ a
    · have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ A by omega) (show 0 ≤ a^2-1 by omega)
      have := Int.mul_nonneg (show 0 ≤ a-4 by omega) (show 0 ≤ 5*a+2 by omega)
      grind
    · omega

theorem three {v : Vertex} (h : v.Valid)
    (ha : 2 ≤ v.a) (hb : 2 ≤ v.b) (hc : 2 ≤ v.c) :
    1 ≤ v.l ∧ v.a+v.b+v.c ≤ 10*v.l := by
  have a := two _ _ _ hb hc h.hA
  have b := two _ _ _ hc ha h.hB
  have c := two _ _ _ ha hb h.hC
  have level := h.level
  have ea := h.hA
  have eb := h.hB
  have ec := h.hC
  have aa := slot _ _ _ _ v.l ha a.1 (by grind) a.2.2
  have bb := slot _ _ _ _ v.l hb b.1 (by grind) b.2.2
  have cc := slot _ _ _ _ v.l hc c.1 (by grind) c.2.2
  omega

theorem coupled {x y : Int} (hx : 1 ≤ x) (hy : 0 ≤ y) : y ≤ x*y := by
  have := Int.mul_le_mul_of_nonneg_right hx hy; grind

/-- Child charge is the rational word bound for a leaf and the frame
bound at this end of an internal edge otherwise. -/
def cost (v : Vertex) (x y : Int) :=
  max v.a (v.b*v.c) +
    (if x = 0 then v.b else max v.b (v.c*v.a)) +
    (if y = 0 then v.c else max v.c (v.a*v.b))

def out (v : Vertex) (x y : Int) := v.A + v.c^2*x + v.b^2*y
def across (v : Vertex) (x y : Int) := v.B*x + v.C*y + v.a^2*x*y
def reserve (x : Int) := if x = 0 then 0 else 30*x-6

theorem nonneg {v : Vertex} (h : v.Valid) :
    0 ≤ v.l ∧ 0 ≤ v.A ∧ 0 ≤ v.B ∧ 0 ≤ v.C := by
  have l := h.low
  have u := h.high
  have f (a b w : Int) (ea : 0 ≤ a) (eb : 0 ≤ b) (e : 24*w = (a^2-1)*(b^2-1))
      (s : a = 0 → b = 1) (t : b = 0 → a = 1) : 0 ≤ w := by
    by_cases q : a ≤ 1 ∨ b ≤ 1
    · have r : a = 1 ∨ b = 1 := by omega
      rcases r with r|r <;> rw [r] at e <;> simp at e <;> omega
    · have := two _ _ w (show 2 ≤ a by omega) (show 2 ≤ b by omega) e
      omega
  exact ⟨by omega, f _ _ _ h.hb h.hc h.hA (fun e => (h.zero.2.1 e).1)
      (fun e => (h.zero.2.2 e).2),
    f _ _ _ h.hc h.ha h.hB (fun e => (h.zero.2.2 e).1) (fun e => (h.zero.1 e).2),
    f _ _ _ h.ha h.hb h.hC (fun e => (h.zero.1 e).1) (fun e => (h.zero.2.1 e).2)⟩

private theorem slot_cost (a b c B x : Int) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hx : 0 ≤ x) (h : 24*B = (c^2-1)*(a^2-1)) :
    (if x = 0 then b else max b (c*a)) ≤ b+12*(B*x) ∨ b < 0 := by
  have q := two _ _ _ hc ha h
  by_cases e : x = 0
  · simp [e]
  have := coupled (show 1 ≤ x by omega) (show 0 ≤ B by omega)
  rw [Int.mul_comm x B] at this
  rw [ite_eq_right e]
  omega

private theorem cost_three {v : Vertex} (h : v.Valid) {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : 2 ≤ v.a) (b : 2 ≤ v.b) (c : 2 ≤ v.c) :
    v.cost x y ≤ 10*v.l + 12*(v.A+v.B*x+v.C*y) := by
  have := three h a b c
  have := two _ _ _ b c h.hA
  have := slot_cost _ v.b _ _ _ a c hx h.hB
  have := slot_cost _ v.c _ _ _ b a hy h.hC
  unfold cost; omega

private theorem two_cost (p q w : Int) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : 24*w = (p^2-1)*(q^2-1)) :
    max p q + max q p + max 1 (p*q) ≤ 12*w := by
  have := two _ _ _ hp hq h
  have := Int.mul_le_mul_of_nonneg_left hq (show 0 ≤ p by omega)
  have := Int.mul_le_mul_of_nonneg_right hp (show 0 ≤ q by omega)
  omega

private theorem cost_two {v : Vertex} (h : v.Valid) {x y : Int}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ex : x = 0 → 2 ≤ v.b) (ey : y = 0 → 2 ≤ v.c)
    (a : 1 ≤ v.a) (b : 1 ≤ v.b) (c : 1 ≤ v.c)
    (large : 2 ≤ v.a ∧ 2 ≤ v.b ∨ 2 ≤ v.b ∧ 2 ≤ v.c ∨ 2 ≤ v.c ∧ 2 ≤ v.a) :
    v.cost x y ≤ 10*v.l + 12*(v.A+v.B*x+v.C*y) := by
  obtain ⟨hl,ha,hb,hc⟩ := nonneg h
  have bx := Int.mul_nonneg hb hx
  have cy := Int.mul_nonneg hc hy
  by_cases u : v.a = 1
  · have := two_cost v.b v.c _ (by omega) (by omega) h.hA
    simp only [cost,u,Int.one_mul,Int.mul_one]
    split <;> split <;> omega
  by_cases t : v.b = 1
  · have := two_cost v.c v.a _ (by omega) (by omega) h.hB
    have := coupled (show 1 ≤ x by omega) hb
    rw [Int.mul_comm x v.B] at this
    simp only [cost,t,Int.one_mul,Int.mul_one]
    split <;> split <;> omega
  by_cases s : v.c = 1
  · have := two_cost v.a v.b _ (by omega) (by omega) h.hC
    have := coupled (show 1 ≤ y by omega) hc
    rw [Int.mul_comm y v.C] at this
    simp only [cost,s,Int.one_mul,Int.mul_one]
    split <;> split <;> omega
  exact cost_three h hx hy (by omega) (by omega) (by omega)

theorem across_nonneg {v : Vertex} (h : v.Valid) {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ v.across x y := by
  have t := nonneg h
  have aa : 0 ≤ v.a^2 := by have := sq v.a 0 h.ha (by decide); grind
  unfold across
  exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg t.2.2.1 hx) (Int.mul_nonneg t.2.2.2 hy))
      (Int.mul_nonneg (Int.mul_nonneg aa hx) hy)


private theorem sq_gain {a x : Int} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    x ≤ a^2*x ∧ (2 ≤ a → 1 ≤ x → x+a ≤ a^2*x) := by
  have t := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ a by omega)
  have f : a ≤ a^2 := by grind
  refine ⟨coupled (by omega) hx, ?_⟩
  intro b c
  have := Int.mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a by omega)
  have e : a ≤ a^2-1 := by grind
  have := coupled c (show 0 ≤ a^2-1 by omega)
  grind

/-- All indices are in units of 12. A rational leaf has incoming
index zero and denominator at least two. The right side includes
all paths first joined here and the surviving outward reserve. -/
theorem step {v : Vertex} (h : v.Valid) {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ex : x = 0 → 2 ≤ v.b) (ey : y = 0 → 2 ≤ v.c) :
    1 ≤ v.out x y ∧
    2*v.cost x y + reserve x + reserve y ≤
      20*v.l + 63*v.across x y + (30*v.out x y-6) := by
  obtain ⟨hl,ha,hb,hc⟩ := nonneg h
  have bx := Int.mul_nonneg hb hx
  have cy := Int.mul_nonneg hc hy
  have a := h.ha
  have b := h.hb
  have c := h.hc
  have z := h.zero
  have cr := across_nonneg h hx hy
  by_cases sm : v.a ≤ 1 ∧ v.b ≤ 1 ∧ v.c ≤ 1
  · have x0 : x ≠ 0 := by omega
    have y0 : y ≠ 0 := by omega
    have xy := coupled (show 1 ≤ x by omega) hy
    have yx := coupled (show 1 ≤ y by omega) hx
    rw [Int.mul_comm y x] at yx
    rcases (show v.a = 0 ∧ v.b = 1 ∧ v.c = 1 ∨ v.a = 1 ∧ v.b = 0 ∧ v.c = 1 ∨
                v.a = 1 ∧ v.b = 1 ∧ v.c = 0 ∨ v.a = 1 ∧ v.b = 1 ∧ v.c = 1 by omega)
      with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩ <;>
      simp [cost,reserve,out,across,e,f,g,x0,y0] <;> omega
  have aa : 1 ≤ v.a := by omega
  have bb : 1 ≤ v.b := by omega
  have cc : 1 ≤ v.c := by omega
  have sx := sq_gain cc hx
  have sy := sq_gain bb hy
  have out1 : 1 ≤ v.out x y := by
    unfold out
    by_cases zero : x = 0 ∧ y = 0
    · have := two _ _ _ (ex zero.1) (ey zero.2) h.hA
      omega
    · omega
  refine ⟨out1,?_⟩
  by_cases lg : 2 ≤ v.a ∧ 2 ≤ v.b ∨ 2 ≤ v.b ∧ 2 ≤ v.c ∨ 2 ≤ v.c ∧ 2 ≤ v.a
  · have cost_bound := cost_two h hx hy ex ey aa bb cc lg
    have q := (sq_gain aa hx).1
    have ac := Int.mul_nonneg (show 0 ≤ v.a^2*x by omega) hy
    have need : 1 ≤ v.A ∨ x ≠ 0 ∨ y ≠ 0 := by
      by_cases zero : x = 0 ∧ y = 0
      · exact .inl (two _ _ _ (ex zero.1) (ey zero.2) h.hA).1
      · omega
    unfold out across reserve
    split <;> split <;> omega
  rcases (show 2 ≤ v.a ∧ v.b = 1 ∧ v.c = 1 ∨ v.a = 1 ∧ 2 ≤ v.b ∧ v.c = 1 ∨
          v.a = 1 ∧ v.b = 1 ∧ 2 ≤ v.c by omega) with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩
  · have x0 : x ≠ 0 := by omega
    have y0 : y ≠ 0 := by omega
    have u := sx.1
    have t := (sq_gain aa hx).2 e (by omega)
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) (show 0 ≤ v.a^2*x by omega)
    simp [reserve,cost,out,across,f,g,x0,y0]; omega
  · have y0 : y ≠ 0 := by omega
    have := sy.2 f (by omega)
    simp [reserve,cost,out,e,g,y0]
    split <;> omega
  · have x0 : x ≠ 0 := by omega
    have := sx.2 g (by omega)
    simp [reserve,cost,out,e,f,x0]
    split <;> omega

/-- A single vertex has three rational leaves. -/
theorem isolated {v : Vertex} (h : v.Valid)
    (ha : 2 ≤ v.a) (hb : 2 ≤ v.b) (hc : 2 ≤ v.c) :
    1 ≤ v.l ∧ v.a+v.b+v.c ≤ 10*v.l := three h ha hb hc

end Vertex
end Jones.Arborescent.Tree
