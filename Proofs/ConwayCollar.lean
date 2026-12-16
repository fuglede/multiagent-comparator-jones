import Proofs.ConwayPillow

/-!
# Balanced collars at a connector, with the original edge offsets

Use J(u,v) = (1-u,v) for the reference pairing. On the right a
positive twist lifts to (u,v+u), on the left to (u,v+u-1).
Record both exponents. The affine offsets of the two faces differ.
-/
namespace Jones.Arborescent.Pillow
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

def J (z : Pt R) : Pt R := (1-z.1,z.2)

structure Collar where
  left : Int
  right : Int

def Collar.n (c : Collar) := c.left+c.right
def Collar.input (c : Collar) : M.Marking := ⟨M.twist c.n,⟨0,-c.left⟩⟩
def Collar.output (c : Collar) : M.Marking := ⟨M.twist (-c.n),⟨0,c.right⟩⟩

theorem formula (c : Collar) (z : Pt R) :
    affine c.input z = (z.1,z.2+(c.left:R)*(z.1-1)+(c.right:R)*z.1) ∧
    affine c.output z = J (affine c.input (J z)) := by
  simp only [affine,linear,shift,Collar.input,Collar.output,M.twist,Collar.n,J,Prod.mk.injEq]
  grind

/-- An opposite pair of twists on the facing ends is compatible
with J, exactly on the lifts. -/
theorem insert (r : Int) (z : Pt R) :
    J (affine (Collar.mk 0 r).input z) = affine (Collar.mk (-r) 0).input (J z) := by
  rw [(formula _ _).1,(formula _ _).1]
  simp only [J,Prod.mk.injEq]; grind

def Cycle (x y z : Collar) :=
  x.right + y.left = 0 ∧ y.right + z.left = 0 ∧ z.right + x.left = 0

theorem balanced (a b c : Int) (h : a+b+c = 0) :
    ∃ x y z : Collar, Cycle x y z ∧ x.n = a ∧ y.n = b ∧ z.n = c := by
  exact ⟨⟨0,a⟩,⟨-a,a+b⟩,⟨-(a+b),0⟩,by simp only [Cycle,Collar.n]; omega⟩

/-- In a cyclic connector, the outer ends of the other two collars
are exactly the collar of the outgoing box after the middle twists
cancel. This fixes both the exponent and its translation. -/
theorem cycle {x y z : Collar} (h : Cycle x y z) :
    (Collar.mk y.left z.right).input = x.output ∧
    (Collar.mk z.left x.right).input = y.output ∧
    (Collar.mk x.left y.right).input = z.output := by
  unfold Cycle at h
  simp only [Collar.input,Collar.output,M.twist,Collar.n,M.Marking.mk.injEq,
    M.mk.injEq,V.mk.injEq,true_and,and_true]
  omega

def compose (a b : M.Marking) : M.Marking :=
  ⟨a.linearPart.mul b.linearPart,M.plus (a.linearPart.act b.offset) a.offset⟩

theorem compose_act (a b : M.Marking) (z : Pt R) :
    affine (compose a b) z = affine a (affine b z) := by
  simp only [compose,affine,linear,shift,M.mul,M.plus,M.act,Prod.mk.injEq]
  grind

def Collar.undo (c : Collar) : M.Marking := ⟨M.twist c.n,⟨0,-c.right⟩⟩
def adjust (a b : Collar) (g : M.Marking) :=
  compose (compose a.input g) b.undo

theorem commute (a b : Collar) (g : M.Marking) (z : Pt R) :
    affine (adjust a b g) (affine b.output z) = affine a.input (affine g z) := by
  have inv : affine b.undo (affine b.output z) = z := by
    obtain ⟨u,v⟩ := z
    simp only [affine,Collar.undo,Collar.output,M.twist,linear,shift,Prod.mk.injEq]
    grind
  unfold adjust
  rw [compose_act,inv,compose_act]

/-- Start with the unmodified edge and its original half-period.
The corrected word now agrees on the whole boundary in the changed
charts. The adjusted translation is computed, never supplied. -/
theorem original_edge {x y : Assembly.Slot} (g : M.Marking)
    (a b : Collar) (ha : a.n = x.n) (hb : b.n = y.n)
    (hd : g.linearPart.det = 1)
    (e : V.Projective (g.linearPart.act y.w) x.x)
    (f : V.Projective (g.linearPart.adj.act x.w) y.x) :
    ∃ d : M.Drawing, (d.word.cost : Int) ≤ x.fee + y.fee ∧ ∀ z : Pt R,
      onSphere (drawn ⟨0,1⟩ ⟨0,0⟩ d) (proj (affine b.output z)) =
        proj (affine a.input (affine g z)) := by
  let e' : Assembly.Edge x y := ⟨g.linearPart,(adjust a b g).offset,hd,e,f⟩
  have ed : e'.marking = adjust a b g := by
    simp only [e',Assembly.Edge.marking,adjust,compose,Collar.input,Collar.undo,ha,hb]
  obtain ⟨d,r,h⟩ := edge (R := R) ⟨0,1⟩ ⟨0,0⟩ e'
  refine ⟨d,h,fun z => ?_⟩
  rw [r,ed,← commute a b g z]
  rfl

end Jones.Arborescent.Pillow
