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

/-- The four possible translations by half-periods, specified by their
two coordinates. A final translation has no crossing cost. -/
structure Marking where
  linearPart : M
  offset : Bool × Bool

structure Drawing where
  word : Word
  halfTurn : Bool × Bool

def Drawing.action (a : Drawing) : Marking := ⟨a.word.val, a.halfTurn⟩

theorem marked_edge (g : Marking) (w w' : V) (k k' : Nat) (hd : g.linearPart.det = 1)
    (hu : (g.linearPart.act w').Fits k) (hw : w.Fits k)
    (hu' : (g.linearPart.adj.act w).Fits k') (hw' : w'.Fits k')
    (unit : w'.pair (g.linearPart.adj.act w) = 1 ∨ w'.pair (g.linearPart.adj.act w) = -1) :
    ∃ a : Drawing, a.action = g ∧ a.word.cost ≤ k+k' := by
  obtain ⟨z,hz,hcost⟩ := edge _ w w' k k' hd hu hw hu' hw' unit
  exact ⟨⟨z,g.offset⟩,by simp [Drawing.action,hz],hcost⟩

end M
end Jones.Arborescent
