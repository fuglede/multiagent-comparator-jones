import Proofs.ConwayAssembly

/-!
# Affine maps on the full pillowcase

In doubled coordinates (u,v), take periods (2,0),(0,2) and the
involution z ↦ -z. Integral offsets are translations by half-periods.
Results hold over every commutative ring, including real coordinates.
-/

namespace Jones.Arborescent.Pillow
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Pt (R : Type) := R × R
variable {R : Type} [CommRing R]

def shift (z : Pt R) (k : V) : Pt R := (z.1+k.q,z.2+k.p)
def period (z : Pt R) (k : V) : Pt R := (z.1+2*k.q,z.2+2*k.p)
def neg (z : Pt R) : Pt R := (-z.1,-z.2)
def linear (g : M) (z : Pt R) : Pt R :=
  (g.a*z.1+g.b*z.2,g.c*z.1+g.d*z.2)
def affine (g : M.Marking) (z : Pt R) := shift (linear g.linearPart z) g.offset

def Deck (x y : Pt R) : Prop := ∃ k, x = period y k ∨ x = period (neg y) k

abbrev Sphere (R : Type) [CommRing R] := Quot (Deck (R := R))

theorem equivariant (g : M.Marking) (z : Pt R) (k : V) :
    affine g (period z k) = period (affine g z) (g.linearPart.act k) ∧
    affine g (period (neg z) k) =
      period (neg (affine g z)) (M.plus (g.linearPart.act k) g.offset) := by
  simp only [affine,shift,linear,period,neg,M.act,M.plus,Prod.mk.injEq]
  grind

def onSphere (g : M.Marking) : Sphere R → Sphere R :=
  Quot.lift (fun z => Quot.mk Deck (affine g z)) (by
    rintro x y ⟨k,e|e⟩
    · exact Quot.sound ⟨_,Or.inl (e ▸ (equivariant g y k).1)⟩
    · exact Quot.sound ⟨_,Or.inr (e ▸ (equivariant g y k).2)⟩)

def move (s t : V) (w : M.Word) (z : Pt R) :=
  affine ⟨w.val,M.Word.offset s t w⟩ z

theorem cat (s t : V) (a b : M.Word) (z : Pt R) :
    move s t (.cat a b) z = move s t a (move s t b z) := by
  simp only [move,affine,linear,shift,M.Word.val,M.Word.offset,M.mul,M.act,M.plus,Prod.mk.injEq]
  grind

theorem rev (s t : V) (w : M.Word) (z : Pt R) :
    move s t (.rev w) (move s t w z) = z ∧ move s t w (move s t (.rev w) z) = z := by
  have e := w.unimodular
  have h : ((w.val.a : R)*w.val.d - (w.val.b : R)*w.val.c) = 1 := by
    have := congrArg (fun i : Int => (i:R)) e
    unfold M.det at this
    grind
  obtain ⟨x,y⟩ := z
  simp only [move,affine,linear,shift,M.Word.val,M.Word.offset,M.inv,V.sign,M.act,Prod.mk.injEq]
  grind

def drawn (s t : V) (d : M.Drawing) : M.Marking :=
  ⟨d.word.val,M.plus (M.Word.offset s t d.word) (M.translation d.halfTurn)⟩

theorem postcompose (s t : V) (d : M.Drawing) (z : Pt R) :
    affine (drawn s t d) z = shift (move s t d.word z) (M.translation d.halfTurn) := by
  simp only [drawn,move,affine,shift,M.plus,Prod.mk.injEq]; grind

/-- Agreement on every point of the torus, via one deck translation
independent of the point. -/
theorem full_lift {s t : V} {d : M.Drawing} {g : M.Marking}
    (h : M.Drawing.realizes s t d g) :
    ∃ k, ∀ z : Pt R, affine (drawn s t d) z = period (affine g z) k := by
  obtain ⟨e,acts⟩ := h
  have a := acts ⟨0,0⟩
  simp [M.modTwo,M.Drawing.move,M.Marking.move,M.Word.move,M.plus,M.act] at a
  let v := (drawn s t d).offset
  have eq : v.q%2 = g.offset.q%2 ∧ v.p%2 = g.offset.p%2 := a
  let k : V := ⟨v.q/2-g.offset.q/2,v.p/2-g.offset.p/2⟩
  have p : v.q = g.offset.q + 2*k.q := by dsimp [k]; omega
  have q : v.p = g.offset.p + 2*k.p := by dsimp [k]; omega
  refine ⟨k,fun z => ?_⟩
  change shift (linear d.word.val z) v = _
  rw [e]
  simp only [shift,period,affine,p,q,Prod.mk.injEq]
  grind

theorem full {s t : V} {d : M.Drawing} {g : M.Marking}
    (h : M.Drawing.realizes s t d g) :
    onSphere (R := R) (drawn s t d) = onSphere g := by
  obtain ⟨k,u⟩ := full_lift (R := R) h
  funext z
  exact Quot.inductionOn z fun x => Quot.sound ⟨k,Or.inl (u x)⟩

theorem edge (s t : V) {a b : Assembly.Slot} (e : Assembly.Edge a b) :
    ∃ d : M.Drawing, onSphere (R := R) (drawn s t d) = onSphere e.marking ∧
      (d.word.cost : Int) ≤ a.fee + b.fee := by
  obtain ⟨c,⟨d,h,rfl⟩,l⟩ := e.draw s t
  exact ⟨d,full h,l⟩

def proj (z : Pt R) : Sphere R := Quot.mk Deck z
def front (x y : R) : Sphere R := proj (x,y)
def back (x y : R) : Sphere R := proj (-x,y)

/-- Rotation through one quarter turn of both faces. -/
theorem quarter (x y : R) :
    onSphere ⟨M.turn,⟨0,1⟩⟩ (front x y) = front y (1-x) ∧
    onSphere ⟨M.turn,⟨0,1⟩⟩ (back x y) = back y (1-x) := by
  constructor
  · apply Quot.sound
    exact ⟨⟨0,0⟩,Or.inl (by simp only [affine,linear,M.turn,shift,period,Prod.mk.injEq]; grind)⟩
  · apply Quot.sound
    exact ⟨⟨0,1⟩,Or.inr (by simp only [affine,linear,M.turn,shift,period,neg,Prod.mk.injEq]; grind)⟩

/-- In the plane of the diagram the first two turns exchange over and
under. The product is a planar half turn. These are pointwise equations
on the entire double of the square. -/
theorem flips (x y : R) :
    onSphere ⟨M.one,⟨1,0⟩⟩ (front x y) = back (1-x) y ∧
    onSphere ⟨M.one,⟨1,0⟩⟩ (back x y) = front (1-x) y ∧
    onSphere ⟨M.one,⟨0,1⟩⟩ (front x y) = back x (1-y) ∧
    onSphere ⟨M.one,⟨0,1⟩⟩ (back x y) = front x (1-y) ∧
    onSphere ⟨M.one,⟨1,1⟩⟩ (front x y) = front (1-x) (1-y) ∧
    onSphere ⟨M.one,⟨1,1⟩⟩ (back x y) = back (1-x) (1-y) := by
  refine ⟨Quot.sound ⟨⟨1,0⟩,Or.inl ?_⟩,Quot.sound ⟨⟨0,0⟩,Or.inl ?_⟩,
    Quot.sound ⟨⟨0,1⟩,Or.inr ?_⟩,Quot.sound ⟨⟨0,1⟩,Or.inr ?_⟩,
    Quot.sound ⟨⟨1,1⟩,Or.inr ?_⟩,Quot.sound ⟨⟨0,1⟩,Or.inr ?_⟩⟩
  all_goals simp only [affine,linear,M.one,shift,period,neg,Prod.mk.injEq] <;> grind

end Jones.Arborescent.Pillow
