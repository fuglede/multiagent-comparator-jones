import ArborescentTopology.TorusWords

/-!
# The transverse boundary word is the product of the two transverse words
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {A B : Set Ball}
    {C : TangleCover X A} {D : TangleCover Y B}

variable {G : Type} [Group G]

abbrev AtPort (C : TangleCover X A) (i : Bool) :=
  FundamentalGroup X (C.port (side i start))

def portMap (C : TangleCover X A) (i : Bool) :
    FundamentalGroup Torus (side i start) →* AtPort C i :=
  FundamentalGroup.map ⟨_,C.embedding.continuous⟩ _

def across (C : TangleCover X A) (i : Bool) := portMap C i (horizontal i)
def around (C : TangleCover X A) (i : Bool) := portMap C i (vertical i)

namespace System

variable {W : Type} [TopologicalSpace W] (w : System W G)

theorem same {a b d e : W} (p : _root_.Path a b) (q : _root_.Path d e)
    (u : ∀ t, p t = q t) : w.val (_root_.Path.Homotopic.Quotient.mk p) = w.val (_root_.Path.Homotopic.Quotient.mk q) := by
  have x := p.source.symm.trans ((u 0).trans q.source)
  have y := p.target.symm.trans ((u 1).trans q.target)
  subst d e
  rw [_root_.Path.ext (funext u)]

def leg (f : C(Torus,W)) (i j : Bool) := (w.pullback f).val (_root_.Path.Homotopic.Quotient.mk (edge i j))

theorem leg_eq {f g : C(Torus,W)} {i j k l : Bool}
    (e : ∀ z, f (belt j z) = g (belt l z)) : w.leg f i j = w.leg g k l :=
  w.same ((edge i j).map f.continuous) ((edge k l).map g.continuous)
    fun t => e (t,phase 0)

theorem transverse (f : C(Torus,W)) (i : Bool) :
    (w.pullback f).val (horizontal i).toPath = (w.leg f i true)⁻¹ * w.leg f i false := by
  change (w.pullback f).val ((_root_.Path.Homotopic.Quotient.mk (edge i false)).trans (_root_.Path.Homotopic.Quotient.mk (edge i true)).symm) = _
  rw [(w.pullback f).trans,(w.pullback f).inv]
  rfl

theorem product (f g h : C(Torus,W)) (l : ∀ z, h (belt false z) = f (belt false z))
    (r : ∀ z, h (belt true z) = g (belt true z))
    (e : ∀ z, f (belt true z) = g (belt false z)) :
    (w.pullback h).val (horizontal false).toPath =
      (w.pullback g).val (horizontal false).toPath *
      (w.pullback f).val (horizontal true).toPath := by
  rw [w.transverse,w.transverse,w.transverse,w.leg_eq (k := true) l,
    w.leg_eq (k := false) r,w.leg_eq (k := false) e,mul_assoc,mul_inv_cancel_left]

theorem longitudinal (f h : C(Torus,W)) (l : ∀ z, h (belt false z) = f (belt false z)) :
    (w.pullback h).val (vertical false).toPath =
      (w.pullback f).val (vertical true).toPath := by
  apply w.same ((spin.map (side false).continuous).map h.continuous)
    ((spin.map (side true).continuous).map f.continuous)
  intro t
  have e := congrArg Prod.fst (start_same false true)
  exact (l (spin t)).trans (congrArg f (Prod.ext e rfl))

end System

end Jones.Arborescent.Pillow.Geometry.Holonomy
