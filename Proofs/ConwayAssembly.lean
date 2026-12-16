import Proofs.ConwayConnector

/-!
# Assembly of marked diagrams on a whole presentation

A plan fixes one simultaneous choice of shifts at each vertex and the
actual gluing at each edge, including the translation after the shifts.
A drawing witnesses one word per edge and per rational leaf. Each edge
is drawn and charged just once. The geometric realization of this syntax
by isotopies of tangle diagrams is outside this module.
-/

namespace Jones.Arborescent.Assembly
open Lean.Grind Tree Connector

structure Slot where
  x : V
  w : V
  n : Int
  pos : 0 ≤ x.q
  unit : V.UnitVal (x.pair w)
  good : (x.shift n).Good (w.shift (-n))

def Slot.fee (s : Slot) := max s.x.q s.w.q
def Slot.charge (s : Slot) (j : Int) := if j = 0 then s.x.q else s.fee

structure Frame (v : Vertex) where
  a : Slot
  b : Slot
  c : Slot
  balance : a.n+b.n+c.n = 0
  wa : a.w = b.x.sum c.x
  wb : b.w = c.x.sum a.x
  wc : c.w = a.x.sum b.x
  eq : v = label a.x.q b.x.q c.x.q v.k
  cap : Triple.Cap v.l v.k

namespace Frame

theorem make {v : Vertex} (h : Witness v) : Nonempty (Frame v) := by
  obtain ⟨⟨x,y,z,hx,hy,hz,h,e⟩,cap⟩ := h
  obtain ⟨a,b,c,bal,i,j,k⟩ := V.mark x y z hx hy hz h
  obtain ⟨p,q,r,_⟩ := V.shifted_connector x y z a b c bal
  rw [p] at i
  rw [q] at j
  rw [r] at k
  refine ⟨⟨⟨x,_,a,hx,h,i⟩,⟨y,_,b,hy,?_,j⟩,⟨z,_,c,hz,?_,k⟩,bal,rfl,rfl,rfl,e,cap⟩⟩
  · rwa [V.rotate_pair] at h
  · rwa [V.rotate_pair,V.rotate_pair] at h

variable {v : Vertex} (f : Frame v)

include f in
theorem witness : Witness v :=
  ⟨⟨f.a.x,f.b.x,f.c.x,f.a.pos,f.b.pos,f.c.pos,by rw [← f.wa]; exact f.a.unit,f.eq⟩,f.cap⟩

theorem denoms : v.a = f.a.x.q ∧ v.b = f.b.x.q ∧ v.c = f.c.x.q := by
  exact ⟨congrArg Vertex.a f.eq,congrArg Vertex.b f.eq,congrArg Vertex.c f.eq⟩

theorem cost (x y : Int) :
    v.cost x y = f.a.fee + f.b.charge x + f.c.charge y := by
  unfold Vertex.cost Slot.charge Slot.fee
  rw [f.wa,f.wb,f.wc,f.denoms.1,f.denoms.2.1,f.denoms.2.2]
  rfl

end Frame

/-- A raw edge matrix before twisting, and the actual translation r
after inserting the balanced twists. -/
structure Edge (a b : Slot) where
  g : M
  r : V
  det : g.det = 1
  toA : V.Projective (g.act b.w) a.x
  toB : V.Projective (g.adj.act a.w) b.x

def Edge.marking {a b : Slot} (e : Edge a b) : M.Marking :=
  ⟨((M.twist a.n).mul e.g).mul (M.twist b.n), e.r⟩

def Edge.Words (s t : V) {a b : Slot} (e : Edge a b) (cost : Int) :=
  ∃ d : M.Drawing, M.Drawing.realizes s t d e.marking ∧ cost = d.word.cost

theorem Edge.draw (s t : V) {a b : Slot} (e : Edge a b) :
    ∃ c, e.Words s t c ∧ c ≤ a.fee + b.fee := by
  obtain ⟨d,r,h⟩ := V.collar_edge s t e.r e.g a.x a.w b.x b.w a.n b.n
      e.det a.pos b.pos a.good b.good b.unit e.toA e.toB
  have := a.pos
  have := b.pos
  exact ⟨d.word.cost,⟨d,r,rfl⟩,by unfold Slot.fee; omega⟩

def LeafWords (a : Slot) (n : Int) :=
  ∃ w : M.Word, w.val.act ⟨1,0⟩ = a.x.shift a.n ∧ n = w.cost

theorem leaf (a : Slot) (h : 2 ≤ a.x.q) :
    ∃ n, LeafWords a n ∧ n ≤ a.x.q := by
  obtain ⟨w,e,c⟩ := V.leaf _ _ a.good h (by rw [V.pair_shift]; exact a.unit)
  change w.cost ≤ a.x.q.toNat at c
  exact ⟨w.cost,⟨w,e,rfl⟩,by omega⟩

inductive Link (a : Slot) : Option Slot → Type
  | endBox (big : 2 ≤ a.x.q) : Link a none
  | middle {b : Slot} (e : Edge a b) : Link a (some b)

inductive Plan : Branch → Option Slot → Type
  | leaf : Plan .leaf none
  | node {v : Vertex} {x y : Branch} {a b : Option Slot} (f : Frame v)
      (p : Plan x a) (g : Link f.b a) (q : Plan y b) (h : Link f.c b) :
      Plan (.node v x y) (some f.a)

def extra : Option Slot → Int
  | none => 0
  | some a => a.fee

def Link.Words (s t : V) {a : Slot} : {o : Option Slot} → Link a o → Int → Prop
  | _, .endBox _, c => LeafWords a c
  | _, .middle e, c => e.Words s t c

def Plan.Words (s t : V) : {x : Branch} → {o : Option Slot} → Plan x o → Int → Prop
  | _, _, .leaf, c => c = 0
  | _, _, .node _ p g q h, c => ∃ j k l m, Words s t p j ∧ g.Words s t k ∧
      Words s t q l ∧ h.Words s t m ∧ c = j+k+l+m

theorem Plan.attach (s t : V) {a : Slot} {x : Branch} {o : Option Slot}
    (p : Plan x o) (h : x.valid) (g : Link a o) :
    (x = .leaf → 2 ≤ a.x.q) ∧
    ∃ c, g.Words s t c ∧ c ≤ a.charge x.index + extra o := by
  cases p with
  | leaf =>
    cases g with
    | endBox big =>
      obtain ⟨d,w,b⟩ := Assembly.leaf a big
      exact ⟨fun _ => big,d,w,by simpa [Slot.charge,Branch.index,extra] using b⟩
  | @node v x y m n f _ _ _ _ =>
    cases g with
    | middle e =>
      obtain ⟨d,w,b⟩ := e.draw s t
      have u : (Branch.node v x y).index ≠ 0 := by
        intro z
        have := (Branch.budget _ h).2.1 z
        contradiction
      exact ⟨by intro; contradiction,d,w,by simpa [Slot.charge,u,extra] using b⟩

theorem Plan.draw (s t : V) {x : Branch} {o : Option Slot} (p : Plan x o) :
    branchData x ∧ ∃ c, p.Words s t c ∧ c + extra o ≤ x.tally.cost := by
  induction p with
  | leaf =>
    exact ⟨trivial,0,rfl,by decide⟩
  | @node v x y a b f p g q h i j =>
    obtain ⟨vx,u,wu,bu⟩ := i
    obtain ⟨vy,w,ww,bw⟩ := j
    obtain ⟨ex,k,wk,bk⟩ := p.attach s t (branch_valid _ vx) g
    obtain ⟨ey,l,wl,bl⟩ := q.attach s t (branch_valid _ vy) h
    obtain ⟨_,eb,ec⟩ := f.denoms
    refine ⟨⟨f.witness,vx,vy,by rwa [eb],by rwa [ec]⟩,u+k+w+l,
      ⟨u,k,w,l,wu,wk,ww,wl,rfl⟩,?_⟩
    simp only [Branch.tally,Score.add,Score.paths,extra,f.cost]
    omega

inductive Picture : Presentation → Type
  | empty : Picture .empty
  | single {v : Vertex} (f : Frame v) (ha : 2 ≤ v.a) (hb : 2 ≤ v.b)
      (hc : 2 ≤ v.c) : Picture (.single v)
  | split {x y : Branch} {a b : Slot} (p : Plan x (some a))
      (g : Edge a b) (q : Plan y (some b)) : Picture (.split x y)
  | sum {x y : Presentation} (p : Picture x) (q : Picture y) : Picture (.sum x y)

def Picture.Words (s t : V) : {x : Presentation} → Picture x → Int → Prop
  | _, .empty, c => c = 0
  | _, .single f _ _ _, c => ∃ j k l, LeafWords f.a j ∧ LeafWords f.b k ∧
      LeafWords f.c l ∧ c = j+k+l
  | _, .split p g q, c => ∃ j k l, p.Words s t j ∧ g.Words s t k ∧ q.Words s t l ∧ c = j+k+l
  | _, .sum p q, c => ∃ j k, Words s t p j ∧ Words s t q k ∧ c = j+k

theorem Plan.proper {x : Branch} {a : Slot} (p : Plan x (some a)) : x.proper := by
  cases p
  trivial

theorem Picture.draw (s t : V) {x : Presentation} (d : Picture x) :
    Evidence x ∧ ∃ c, d.Words s t c ∧ c ≤ x.score.cost := by
  induction d with
  | empty => exact ⟨trivial,0,rfl,by decide⟩
  | @single v f ha hb hc =>
    obtain ⟨a,b,c⟩ := f.denoms
    obtain ⟨j,u,ba⟩ := leaf f.a (by omega)
    obtain ⟨k,w,bb⟩ := leaf f.b (by omega)
    obtain ⟨l,r,bc⟩ := leaf f.c (by omega)
    exact ⟨⟨f.witness,ha,hb,hc⟩,j+k+l,⟨j,k,l,u,w,r,rfl⟩,by simp [Presentation.score]; omega⟩
  | split p g q =>
    obtain ⟨vx,j,u,a⟩ := p.draw s t
    obtain ⟨k,w,b⟩ := g.draw s t
    obtain ⟨vy,l,r,c⟩ := q.draw s t
    simp only [extra] at a c
    exact ⟨⟨vx,vy,p.proper,q.proper⟩,j+k+l,⟨j,k,l,u,w,r,rfl⟩,by
      simp only [Presentation.score,Branch.close,Score.add,Score.paths]; omega⟩
  | sum p q i j =>
    obtain ⟨vx,k,u,a⟩ := i
    obtain ⟨vy,l,w,b⟩ := j
    exact ⟨⟨vx,vy⟩,k+l,⟨k,l,u,w,rfl⟩,by simp only [Presentation.score,Score.add]; omega⟩

/-- Global word theorem. Every crossing counted here belongs to a
specific leaf or edge word realizing the supplied marked data. -/
theorem main (s t : V) {x : Presentation} (d : Picture x) :
    let b := x.score
    b.Bounds ∧ (b.level = 0 ↔ x.trivial) ∧ (b.level = 1 → first x) ∧
    (b.curvature < 48 → x.trivial) ∧ (b.curvature = 48*b.level → sharp x) ∧
    ∃ c, d.Words s t c ∧ 2*c ≤ 63*b.level ∧ 24*c ≤ 5*b.curvature ∧
      (24*c = 5*b.curvature → sharp x) := by
  obtain ⟨v,c,w,h⟩ := d.draw s t
  obtain ⟨a,b,k,z,u,p,q⟩ := paper _ v
  exact ⟨a,z,level_one v.valid,u,p,c,w,by omega,by omega,fun e => q (by omega)⟩

end Jones.Arborescent.Assembly
