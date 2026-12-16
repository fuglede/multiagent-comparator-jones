import Proofs.ConwayWords

/-!
# Boundary markings in the three slots of a Conway connector

The action on slopes and the retained permutation of the branch points
are separate data. The pillowcase correspondence, the interpretation of
the generators as diagram operations, and isotopy of the connector are
topological inputs to the application in the paper.
-/
namespace Jones.Arborescent
open Lean.Grind

structure V where
  q : Int
  p : Int
deriving DecidableEq, Repr

namespace V

def sum (u v : V) : V := ⟨u.q*v.q,u.p*v.q+u.q*v.p⟩
def pair (u v : V) := u.q*v.p+u.p*v.q
def shift (u : V) (n : Int) : V := ⟨u.q,u.p+n*u.q⟩
def sign (u : V) (s : Int) : V := ⟨s*u.q,s*u.p⟩
def dual (v : V) : V := ⟨v.q,-v.p⟩
def Fits (u : V) (k : Int) : Prop :=
  -k ≤ u.q ∧ u.q ≤ k ∧ -k ≤ u.p ∧ u.p ≤ k

theorem eq {x y : V} (a : x.q = y.q) (b : x.p = y.p) : x = y := by
  cases x; cases y; simp_all

theorem shift_sum (x y : V) (a b : Int) :
    (x.shift a).sum (y.shift b) = (x.sum y).shift (a+b) := by
  apply eq <;> simp only [shift,sum] <;> grind
theorem pair_shift (x y : V) (n : Int) :
    (x.shift n).pair (y.shift (-n)) = x.pair y := by
  simp only [shift,pair]; grind

theorem rotate_pair (x y z : V) :
    x.pair (y.sum z) = y.pair (z.sum x) := by
  simp only [pair,sum]; grind

theorem shifted_connector (x y z : V) (a b c : Int) (h : a+b+c = 0) :
    (y.shift b).sum (z.shift c) = (y.sum z).shift (-a) ∧
    (z.shift c).sum (x.shift a) = (z.sum x).shift (-b) ∧
    (x.shift a).sum (y.shift b) = (x.sum y).shift (-c) ∧
    (x.shift a).pair ((y.shift b).sum (z.shift c)) = x.pair (y.sum z) := by
  rw [shift_sum,shift_sum,shift_sum,show b+c = -a by omega,
    show c+a = -b by omega,show a+b = -c by omega,pair_shift]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Fits.sign {x : V} {s k : Int} (hx : x.Fits k) (hs : s = 1 ∨ s = -1) :
    (x.sign s).Fits k := by
  rcases hs with rfl|rfl <;> simp [V.sign,Fits] at * <;> omega
theorem Fits.dual {x : V} {k} (hx : x.Fits k) : x.dual.Fits k := by
  simp [V.dual,Fits] at *; omega
end V

namespace M
def act (g : M) (u : V) : V := ⟨g.a*u.q+g.b*u.p,g.c*u.q+g.d*u.p⟩
def frame (u w : V) : M := ⟨u.q,w.q,u.p,w.p⟩

theorem frame_small (u w : V) (k : Nat) (hu : u.Fits k) (hw : w.Fits k) :
    (frame u w).Small k := by
  simp only [V.Fits,Small,frame] at *; omega

theorem move_frame (g : M) (u w : V) :
    g.mul (frame u w) = frame (g.act u) (g.act w) := rfl

theorem adj_pair (g : M) (u v : V) :
    (g.act u).pair v = u.pair (g.adj.act v) := by
  simp only [act,adj,V.pair]; grind

theorem undo (g : M) (w : V) (hd : g.det = 1) :
    g.act (g.adj.act w).dual = w.dual := by
  unfold det at hd
  apply V.eq <;> simp only [act,adj,V.dual] <;> grind

/-- The compensating twist on each end has the correct effect from
both vertex charts, even when both ends change at once. -/
theorem remark (g : M) (w w' : V) (a b : Int) :
    let t := ((twist a).mul g).mul (twist b)
    t.act (w'.shift (-b)) = (g.act w').shift a ∧
    t.adj.act (w.shift (-a)) = (g.adj.act w).shift b ∧ t.det = g.det := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply V.eq <;> simp only [act,mul,twist,V.shift] <;> grind
  · apply V.eq <;> simp only [act,adj,mul,twist,V.shift] <;> grind
  · rw [det_mul,det_mul]; simp [twist,det]

/-- A column may change sign independently of the column at the other
end. The inverse word has the same cost as the original word. -/
theorem edge (g : M) (w w' : V) (k k' : Nat) (hd : g.det = 1)
    (hu : (g.act w').Fits k) (hw : w.Fits k)
    (hu' : (g.adj.act w).Fits k') (hw' : w'.Fits k')
    (unit : w'.pair (g.adj.act w) = 1 ∨ w'.pair (g.adj.act w) = -1) :
    g.Draw (k+k') := by
  let t := -(w'.pair (g.adj.act w))
  have ht : t = 1 ∨ t = -1 := by unfold t; omega
  let B := frame w' ((g.adj.act w).dual.sign t)
  have detB : B.det = 1 := by
    have e : B.det = -(w'.pair (g.adj.act w))*t := by
      simp only [B,det,frame,V.dual,V.sign,V.pair]; grind
    rw [e]; change t*t = 1
    rcases ht with h|h <;> rw [h] <;> decide
  have act_sign (x : V) : g.act (x.sign t) = (g.act x).sign t := by
    apply V.eq <;> simp only [act,V.sign] <;> grind
  have smallA : (g.mul B).Small k := by
    unfold B
    rw [move_frame,act_sign,undo g w hd]
    exact frame_small _ _ _ hu (hw.dual.sign ht)
  have smallB : B.Small k' := frame_small _ _ _ hw' (hu'.dual.sign ht)
  have a := short k _ (by rw [det_mul,hd,detB]; decide) smallA
  have b := short k' _ detB smallB
  have z := a.cat b.rev
  rwa [cancel g B detB] at z

/-- Half-period coordinates are doubled integers. Translation parts are
read modulo two. The input word and output word can move the origin. -/
def plus (x y : V) : V := ⟨x.q+y.q,x.p+y.p⟩
def modTwo (x y : V) := x.q%2 = y.q%2 ∧ x.p%2 = y.p%2

theorem Word.unimodular (w : Word) : w.val.det = 1 := by
  induction w with
  | empty | S | T => decide
  | cat x y i j => rw [val,det_mul,i,j]; decide
  | rev w ih => simp only [val,det,inv] at *; grind

/-- s and t are the actual displacements of the two generators.
Any choices of lifts to integer pairs work. -/
def Word.offset (s t : V) : Word → V
  | .empty => ⟨0,0⟩
  | .S => s
  | .T => t
  | .cat u v => plus (u.val.act (offset s t v)) (offset s t u)
  | .rev u => (u.val.inv.act (offset s t u)).sign (-1)

def Word.move (s t : V) (w : Word) (x : V) : V :=
  plus (w.val.act x) (offset s t w)

theorem Word.cat_move (s t : V) (u v : Word) (x : V) :
    move s t (cat u v) x = move s t u (move s t v x) := by
  apply V.eq <;> simp only [move,offset,val,mul,act,plus] <;> grind

theorem Word.rev_move (s t : V) (w : Word) (x : V) :
    move s t (rev w) (move s t w x) = x ∧ move s t w (move s t (rev w) x) = x := by
  have h := unimodular w
  unfold det at h
  constructor <;> apply V.eq <;>
    simp only [move,offset,val,inv,act,plus,V.sign] <;> grind

theorem Word.congr_move (s t : V) (w : Word) {x y : V} (h : modTwo x y) :
    modTwo (move s t w x) (move s t w y) := by
  unfold modTwo at h
  have a : x.q = y.q + 2*(x.q/2-y.q/2) := by omega
  have b : x.p = y.p + 2*(x.p/2-y.p/2) := by omega
  have aux (c d f : Int) :
      (c*x.q+d*x.p+f)%2 = (c*y.q+d*y.p+f)%2 := by
    have e : c*x.q+d*x.p+f = c*y.q+d*y.p+f + 2*(c*(x.q/2-y.q/2)+d*(x.p/2-y.p/2)) := by
      conv => lhs; rw [a,b]
      grind
    omega
  exact ⟨aux w.val.a w.val.b (offset s t w).q,aux w.val.c w.val.d (offset s t w).p⟩

structure Marking where
  linearPart : M
  offset : V

def Marking.move (g : Marking) (x : V) := plus (g.linearPart.act x) g.offset

structure Drawing where
  word : Word
  halfTurn : Bool × Bool

def bit (x : Bool) : Int := if x then 1 else 0
def translation (v : Bool × Bool) : V := ⟨bit v.1,bit v.2⟩

def Drawing.move (s t : V) (d : Drawing) (x : V) :=
  plus (Word.move s t d.word x) (translation d.halfTurn)

/-- Exact equality of the linear lifts and agreement on every branch
point. This retains the permutation, even if the replacement word
alone moved the marked points differently from the given gluing. -/
def Drawing.realizes (s t : V) (d : Drawing) (g : Marking) :=
  d.word.val = g.linearPart ∧ ∀ x : V, modTwo (move s t d x) (g.move x)

private theorem parity (a b : Int) :
    ∃ r : Bool, ∀ z : Int, (z+a+bit r)%2 = (z+b)%2 := by
  by_cases e : a%2 = b%2
  · exact ⟨false,fun z => by simp [bit]; omega⟩
  exact ⟨true,fun z => by simp [bit]; omega⟩

theorem correct_marks (g : Marking) (s t : V) (w : Word) (e : w.val = g.linearPart) :
    ∃ r, Drawing.realizes s t ⟨w,r⟩ g := by
  obtain ⟨a,ha⟩ := parity (Word.offset s t w).q g.offset.q
  obtain ⟨b,hb⟩ := parity (Word.offset s t w).p g.offset.p
  refine ⟨(a,b),e,fun x => ?_⟩
  simp only [modTwo,Drawing.move,Word.move,Marking.move,plus,translation,e]
  exact ⟨ha _,hb _⟩

theorem marked_edge (g : Marking) (s t w w' : V) (k k' : Nat) (hd : g.linearPart.det = 1)
    (hu : (g.linearPart.act w').Fits k) (hw : w.Fits k)
    (hu' : (g.linearPart.adj.act w).Fits k') (hw' : w'.Fits k')
    (unit : w'.pair (g.linearPart.adj.act w) = 1 ∨ w'.pair (g.linearPart.adj.act w) = -1) :
    ∃ a : Drawing, Drawing.realizes s t a g ∧ a.word.cost ≤ k+k' := by
  obtain ⟨z,hz,hcost⟩ := edge _ w w' k k' hd hu hw hu' hw' unit
  obtain ⟨r,h⟩ := correct_marks g s t z hz
  exact ⟨⟨z,r⟩,h,hcost⟩

end M
end Jones.Arborescent
