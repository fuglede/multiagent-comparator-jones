import Proofs.ConwayMarking
import Proofs.ConwayTriple

/-!
# Integral weights at a determinant-one connector

The local label is constructed by integer division. Exact divisibility,
zero-denominator constraints and a balanced choice of markings all
follow from the one signed determinant equation.
-/
namespace Jones.Arborescent
open Lean.Grind Tree

namespace Connector
def Primitive (x y : Int) := ∃ i j : Int, V.UnitVal (x*i+y*j)

theorem slots (x y z : V) (h : V.UnitVal (x.pair (y.sum z))) :
    Primitive x.q y.q := by
  refine ⟨(y.sum z).p, x.p*z.q,?_⟩
  have e : x.q*(y.sum z).p + y.q*(x.p*z.q) = x.pair (y.sum z) := by
    simp only [V.sum,V.pair]; grind
  rwa [e]

private theorem moduli {x y : Int} (h : Primitive x y) :
    (x%2 ≠ 0 ∨ y%2 ≠ 0) ∧ (x%3 ≠ 0 ∨ y%3 ≠ 0) := by
  obtain ⟨i,j,h⟩ := h
  unfold V.UnitVal at h
  constructor
  · by_cases s : x%2 = 0 ∧ y%2 = 0
    · have a : x = 2*(x/2) := by omega
      have b : y = 2*(y/2) := by omega
      have q : x*i+y*j = 2*((x/2)*i+(y/2)*j) := by
        conv => lhs; rw [a,b]
        grind
      omega
    · omega
  · by_cases s : x%3 = 0 ∧ y%3 = 0
    · have a : x = 3*(x/3) := by omega
      have b : y = 3*(y/3) := by omega
      have q : x*i+y*j = 3*((x/3)*i+(y/3)*j) := by
        conv => lhs; rw [a,b]
        grind
      omega
    · omega

private theorem eight (x : Int) (h : x%2 ≠ 0) : 8 ∣ x^2-1 := by
  rcases (show x = 4*(x/4)+1 ∨ x = 4*(x/4)+3 by omega) with e|e
  · refine ⟨2*(x/4)^2+(x/4),?_⟩
    conv => lhs; rw [e]
    grind
  · refine ⟨2*(x/4)^2+3*(x/4)+1,?_⟩
    conv => lhs; rw [e]
    grind

private theorem three (x : Int) (h : x%3 ≠ 0) : 3 ∣ x^2-1 := by
  rcases (show x = 3*(x/3)+1 ∨ x = 3*(x/3)+2 by omega) with e|e
  · refine ⟨3*(x/3)^2+2*(x/3),?_⟩
    conv => lhs; rw [e]
    grind
  · refine ⟨3*(x/3)^2+4*(x/3)+1,?_⟩
    conv => lhs; rw [e]
    grind

theorem factors {x y : Int} (h : Primitive x y) :
    (8 ∣ x^2-1 ∨ 8 ∣ y^2-1) ∧ (3 ∣ x^2-1 ∨ 3 ∣ y^2-1) := by
  obtain ⟨a,b⟩ := moduli h
  exact ⟨a.imp (eight x) (eight y),b.imp (three x) (three y)⟩

private theorem mul_two {a b d : Int} (h : d ∣ a ∨ d ∣ b) : d ∣ a*b := by
  rcases h with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact ⟨u*b,by grind⟩
  · exact ⟨a*u,by grind⟩

private theorem mul_three {a b c d : Int} (h : d ∣ a ∨ d ∣ b)
    (i : d ∣ b ∨ d ∣ c) (j : d ∣ c ∨ d ∣ a) : d*d ∣ a*b*c := by
  rcases h with ⟨u,rfl⟩|⟨u,rfl⟩
  · rcases i with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact ⟨u*v*c,by grind⟩
    · exact ⟨u*b*v,by grind⟩
  · rcases j with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact ⟨a*u*v,by grind⟩
    · exact ⟨v*u*c,by grind⟩

theorem pair_exact {a b : Int} (h : Primitive a b) :
    24 ∣ (a^2-1)*(b^2-1) := by
  obtain ⟨u,hu⟩ := mul_two (factors h).1
  obtain ⟨v,hv⟩ := mul_two (factors h).2
  exact ⟨3*u-v,by omega⟩

theorem triple_exact {a b c : Int} (h : Primitive a b) (i : Primitive b c) (j : Primitive c a) :
    576 ∣ (a^2-1)*(b^2-1)*(c^2-1) := by
  obtain ⟨u,hu⟩ := mul_three (factors h).1 (factors i).1 (factors j).1
  obtain ⟨v,hv⟩ := mul_three (factors h).2 (factors i).2 (factors j).2
  exact ⟨v-7*u,by omega⟩

private theorem one {x y : Int} (h : Primitive x y) (hx : x = 0) (hy : 0 ≤ y) :
    y = 1 := by
  obtain ⟨i,j,h⟩ := h
  simp only [V.UnitVal,hx,Int.zero_mul,Int.zero_add] at h
  by_cases z : y = 0
  · subst y; simp at h
  by_cases p : j = 0
  · subst j; simp at h
  by_cases t : j > 0
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hy
    simp at this; omega
  · have := Int.mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hy
    simp at this; omega

private theorem flip {x y : Int} (h : Primitive x y) : Primitive y x := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,by rwa [Int.add_comm]⟩

def label (a b c k : Int) : Vertex :=
  ⟨a,b,c, ((b^2-1)*(c^2-1))/24, ((c^2-1)*(a^2-1))/24, ((a^2-1)*(b^2-1))/24,
    ((a^2-1)*(b^2-1)*(c^2-1))/576,k⟩

theorem local_data (x y z : V) (k : Int) (a : 0 ≤ x.q) (b : 0 ≤ y.q) (c : 0 ≤ z.q)
    (h : V.UnitVal (x.pair (y.sum z)))
    (cap : Triple.Cap (label x.q y.q z.q k).l k) :
    (label x.q y.q z.q k).Valid ∧ V.CanMark x y z := by
  have ab := slots _ _ _ h
  rw [V.rotate_pair] at h
  have bc := slots _ _ _ h
  rw [V.rotate_pair] at h
  have ca := slots _ _ _ h
  rw [V.rotate_pair] at h
  have low := cap.compare
  refine ⟨⟨a,b,c,Int.mul_ediv_cancel' (pair_exact bc),Int.mul_ediv_cancel' (pair_exact ca),
    Int.mul_ediv_cancel' (pair_exact ab),Int.mul_ediv_cancel' (triple_exact ab bc ca),
    ⟨fun e => ⟨one ab e b,one (flip ca) e c⟩,
     fun e => ⟨one bc e c,one (flip ab) e a⟩,
     fun e => ⟨one ca e a,one (flip bc) e b⟩⟩,low.1,low.2.1⟩,V.mark _ _ _ a b c h⟩

/-- The arithmetic input for one vertex. The jet evidence concerns
the level and curvature of this very label. -/
def Witness (v : Vertex) : Prop :=
  (∃ x y z : V, 0 ≤ x.q ∧ 0 ≤ y.q ∧ 0 ≤ z.q ∧
    V.UnitVal (x.pair (y.sum z)) ∧ v = label x.q y.q z.q v.k) ∧ Triple.Cap v.l v.k

theorem Witness.valid {v : Vertex} (h : Witness v) : v.Valid := by
  obtain ⟨⟨x,y,z,a,b,c,h,e⟩,cap⟩ := h
  have g : Triple.Cap (label x.q y.q z.q v.k).l v.k := by rwa [← e]
  have t := (local_data x y z v.k a b c h g).1
  rwa [← e] at t

def branchData : Branch → Prop
  | .leaf => True
  | .node v x y => Witness v ∧ branchData x ∧ branchData y ∧
      (x = .leaf → 2 ≤ v.b) ∧ (y = .leaf → 2 ≤ v.c)

theorem branch_valid (x : Branch) (h : branchData x) : x.valid := by
  induction x with
  | leaf => trivial
  | node v x y i j =>
    simp only [branchData] at h
    exact ⟨h.1.valid,i h.2.1,j h.2.2.1,h.2.2.2⟩

def Evidence : Presentation → Prop
  | .empty => True
  | .single v => Witness v ∧ 2 ≤ v.a ∧ 2 ≤ v.b ∧ 2 ≤ v.c
  | .split x y => branchData x ∧ branchData y ∧ x.proper ∧ y.proper
  | .sum x y => Evidence x ∧ Evidence y

theorem Evidence.valid {t : Presentation} (h : Evidence t) : t.valid := by
  induction t with
  | empty => trivial
  | single v =>
    simp only [Evidence] at h
    exact ⟨h.1.valid,h.2⟩
  | split x y =>
    simp only [Evidence] at h
    exact ⟨branch_valid x h.1,branch_valid y h.2.1,h.2.2⟩
  | sum a b i j => exact ⟨i h.1,j h.2⟩

private theorem small {a d : Int} (ha : 2 ≤ a) (hd : 1 ≤ d)
    (e : 24 = (a^2-1)*d) : a = 2 ∨ a = 3 ∨ a = 5 := by
  by_cases u : 6 ≤ a
  · have := Vertex.sq a 6 u (by decide)
    have := Int.mul_nonneg (show 0 ≤ a^2-1 by omega) (show 0 ≤ d-1 by omega)
    grind
  by_cases w : a = 4
  · rw [w] at e; omega
  omega

def Poincare (v : Vertex) : Prop :=
  (v.a = 2 ∨ v.b = 2 ∨ v.c = 2) ∧ (v.a = 3 ∨ v.b = 3 ∨ v.c = 3) ∧
  (v.a = 5 ∨ v.b = 5 ∨ v.c = 5)

theorem pin {v : Vertex} (h : v.Valid) (ha : 2 ≤ v.a) (hb : 2 ≤ v.b) (hc : 2 ≤ v.c)
    (hl : v.l = 1) : Poincare v := by
  have A := h.hA
  have B := h.hB
  have C := h.hC
  have L := h.level
  have x := small ha (Vertex.two _ _ _ hb hc A).1 (by grind)
  have y := small hb (Vertex.two _ _ _ hc ha B).1 (by grind)
  have z := small hc (Vertex.two _ _ _ ha hb C).1 (by grind)
  have := Vertex.isolated h ha hb hc
  have pair (a b w : Int) (e : 24*w = (a^2-1)*(b^2-1)) :
      (a ≠ 2 ∨ b ≠ 2) ∧ (a ≠ 3 ∨ b ≠ 3) := by
    constructor <;> grind
  have := pair _ _ _ A
  have := pair _ _ _ B
  have := pair _ _ _ C
  unfold Poincare
  omega

def sharp : Presentation → Prop
  | .empty => True
  | .single v => Poincare v ∧ v.k = 48
  | .split .. => False
  | .sum x y => sharp x ∧ sharp y

private theorem classify {t : Presentation} (h : Evidence t) (p : t.extremal) : sharp t := by
  induction t with
  | empty => trivial
  | split x y => exact False.elim p
  | single v =>
    obtain ⟨w,a,b,c⟩ := h
    have := w.2.compare.2.2.1 p
    have := (Vertex.isolated w.valid a b c).1
    simp only [Presentation.extremal] at p
    exact ⟨pin w.valid a b c (by omega),by omega⟩
  | sum x y i j => exact ⟨i h.1 p.1,j h.2 p.2⟩

/-- All costs count crossings of a constructed presentation. Recognition
of the knot type and lower bounds on minimum crossing number are separate. -/
theorem paper (t : Presentation) (h : Evidence t) :
    let s := t.score
    s.Bounds ∧ 2*s.cost ≤ 63*s.level ∧ 24*s.cost ≤ 5*s.curvature ∧
    (s.level = 0 ↔ t.trivial) ∧ (s.curvature < 48 → t.trivial) ∧
    (s.curvature = 48*s.level → sharp t) ∧
    (24*s.cost = 5*s.curvature → sharp t) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := t.bounds h.valid
  exact ⟨a,b,c,d,e,fun p => classify h (f.mp p), fun p => classify h (g p)⟩

/-- The only possible branch at a level-one internal gluing. -/
def trefoil : Branch → Prop
  | .leaf => False
  | .node v x y => x = .leaf ∧ y = .leaf ∧ v.a = 1 ∧
      ((v.b = 2 ∧ v.c = 3) ∨ (v.b = 3 ∧ v.c = 2))

private theorem cherry {b : Branch} (h : b.valid) (e : b.index = 1)
    (l : b.tally.level = 0) : trefoil b := by
  cases b with
  | leaf => simp [Branch.index] at e
  | node v x y =>
    obtain ⟨hv,vx,vy,ex,ey⟩ := h
    obtain ⟨hx,nx,sx,_⟩ := x.budget vx
    obtain ⟨hy,ny,sy,_⟩ := y.budget vy
    obtain ⟨hl,ha,hb,hc⟩ := Vertex.nonneg hv
    have := sx.1
    have := sy.1
    have cr := Vertex.across_nonneg hv hx hy
    simp only [Branch.tally,Score.add,Score.paths] at l
    have zero : v.l = 0 := by omega
    have ax : v.across x.index y.index = 0 := by omega
    simp only [Branch.index,Vertex.out] at e
    have px := Int.mul_nonneg (show 0 ≤ v.c^2 by have := Vertex.sq _ 0 hv.hc (by decide); omega) hx
    have py := Int.mul_nonneg (show 0 ≤ v.b^2 by have := Vertex.sq _ 0 hv.hb (by decide); omega) hy
    have left : x.index = 0 := by
      by_cases a : 1 ≤ x.index
      · by_cases c : 2 ≤ v.c
        · have u := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ v.c^2 by have := Vertex.sq _ 0 hv.hc (by decide); omega)
          have := Vertex.sq _ 2 c (by decide)
          simp at u
          omega
        have b : 1 ≤ y.index := by
          by_cases p : y.index = 0
          · have := ey (ny p); omega
          omega
        by_cases f : v.a = 0
        · obtain ⟨i,j⟩ := hv.zero.1 f
          simp [i,j] at e
          omega
        have := hv.ha
        have aa := Vertex.sq _ 1 (show 1 ≤ v.a by omega) (by decide)
        have g := Vertex.coupled (show 1 ≤ v.a^2 by omega) hx
        have t := Vertex.coupled (show 1 ≤ v.a^2*x.index by omega) hy
        have := Int.mul_nonneg hb hx
        have := Int.mul_nonneg hc hy
        unfold Vertex.across at ax
        omega
      omega
    have x0 := nx left
    have bv := ex x0
    have right : y.index = 0 := by
      by_cases a : 1 ≤ y.index
      · have := Vertex.sq _ 2 bv (by decide)
        have u := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ v.b^2 by omega)
        simp at u; omega
      omega
    have y0 := ny right
    have cv := ey y0
    simp [left,right] at e
    have t := (Vertex.two _ _ _ bv cv hv.hA).2.2 e
    have d := hv.level
    have r := hv.hA
    have s : v.a^2 = 1 := by grind
    have aa := hv.ha
    have a1 : v.a = 1 := by
      by_cases f : 2 ≤ v.a
      · have := Vertex.sq _ 2 f (by decide); omega
      by_cases g : v.a = 0
      · simp [g] at s
      omega
    exact ⟨x0,y0,a1,by omega⟩

def first : Presentation → Prop
  | .empty => False
  | .single v => Poincare v
  | .split x y => trefoil x ∧ trefoil y
  | .sum x y => (first x ∧ y.trivial) ∨ (x.trivial ∧ first y)

theorem level_one {t : Presentation} (h : t.valid) (l : t.score.level = 1) : first t := by
  induction t with
  | empty => simp [Presentation.score,Score.zero] at l
  | single v => exact pin h.1 h.2.1 h.2.2.1 h.2.2.2 l
  | split x y =>
    obtain ⟨a,b,p,q⟩ := h
    obtain ⟨hx,nx,sx,_⟩ := x.budget a
    obtain ⟨hy,ny,sy,_⟩ := y.budget b
    have xp : x.index ≠ 0 := by intro e; rw [nx e] at p; exact p
    have yp : y.index ≠ 0 := by intro e; rw [ny e] at q; exact q
    have := sx.1
    have := sy.1
    have := Vertex.coupled (show 1 ≤ x.index by omega) hy
    have u := Vertex.coupled (show 1 ≤ y.index by omega) hx
    rw [Int.mul_comm y.index] at u
    simp only [Presentation.score,Branch.close,Score.add,Score.paths] at l
    exact ⟨cherry a (by omega) (by omega),cherry b (by omega) (by omega)⟩
  | sum x y i j =>
    have u := x.bounds h.1
    have v := y.bounds h.2
    have := u.1.1
    have := v.1.1
    simp only [Presentation.score,Score.add] at l
    by_cases z : x.score.level = 0
    · exact .inr ⟨u.2.2.2.1.mp z,j h.2 (by omega)⟩
    exact .inl ⟨i h.1 (by omega),v.2.2.2.1.mp (by omega)⟩

end Connector
end Jones.Arborescent
