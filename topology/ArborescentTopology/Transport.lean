import ArborescentTopology.GroupCover

/-!
# Integration with values in an arbitrary group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree Small short_paths)

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {c : Cochain X G} {x y z : X}

/-- Path transport, with the multiplication convention of
Mathlib's fundamental group. -/
structure System (X G : Type) [TopologicalSpace X] [Group G] where
  val : ∀ {x y : X}, Route x y → G
  trans : ∀ {x y z : X} (p : Route x y) (q : Route y z), val (p.trans q) = val q * val p

theorem System.refl (w : System X G) (x : X) : w.val (.refl x) = 1 := by
  have t := w.trans (.refl x) (.refl x)
  rw [_root_.Path.Homotopic.Quotient.refl_trans] at t
  exact mul_left_cancel (t.symm.trans (mul_one _).symm)

theorem System.inv (w : System X G) (p : Route x y) : w.val p.symm = (w.val p)⁻¹ := by
  have t := w.trans p p.symm
  rw [_root_.Path.Homotopic.Quotient.trans_symm,w.refl] at t
  exact eq_inv_of_mul_eq_one_left t.symm

def System.loops (w : System X G) (x : X) : FundamentalGroup X x →* G where
  toFun p := w.val p.toPath
  map_mul' p q := w.trans q.toPath p.toPath
  map_one' := w.refl x

theorem map_trans (f : C(X,Y)) (p : Route x y) (q : Route y z) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using _root_.Path.Homotopic.Quotient.ind with
    | mk q => exact congrArg _root_.Path.Homotopic.Quotient.mk (p.map_trans q f.continuous)

def System.pullback (w : System Y G) (f : C(X,Y)) : System X G where
  val p := w.val (p.map f)
  trans p q := by rw [map_trans,w.trans]

theorem Flat.path (h : Flat c) (γ : C(I,X)) : ∃ f, Primitive (pull c γ) f := by
  let e : Fibre c := ⟨γ 0,1⟩
  have t := Fibre.primitive h ((Fibre.cover h).liftPath γ e rfl).continuous
  rw [(Fibre.cover h).liftPath_lifts] at t
  exact ⟨_,t⟩

def along (h : Flat c) (γ : Route x y) : G :=
  ((Fibre.cover h).monodromy γ ⟨⟨x,1⟩,rfl⟩).val.label

theorem lift_value (h : Flat c) (γ : _root_.Path x y)
    (e : Fibre.base (c := c) ⁻¹' {x}) {f : I → G} (a : Primitive (pull c γ) f) :
    ((Fibre.cover h).monodromy (.mk γ) e).val.label = f 1 * (f 0)⁻¹ * e.val.label := by
  let p := Fibre.cover h
  let u := p.liftPath (γ : C(I,X)) e.val (γ.source.trans (Eq.symm e.prop))
  have g : Primitive (pull c γ) (Fibre.label ∘ u) := by
    have d := Fibre.primitive h u.continuous
    rw [show Fibre.base ∘ u = γ from p.liftPath_lifts ..] at d
    exact d
  have s := a.compare g 0 1
  change _ * (u 0).label = _ * (u 1).label at s
  rw [show u 0 = e.val from p.liftPath_zero ..] at s
  rw [IsCoveringMap.coe_monodromy_mk,mul_assoc,s,mul_inv_cancel_left]

theorem integrate (h : Flat c) (γ : _root_.Path x y) {f : I → G} (a : Primitive (pull c γ) f) :
    along h (.mk γ) = f 1 * (f 0)⁻¹ :=
  (lift_value h γ ⟨⟨x,1⟩,rfl⟩ a).trans (mul_one _)

theorem action (h : Flat c) (γ : Route x y) (e : Fibre.base (c := c) ⁻¹' {x}) :
    ((Fibre.cover h).monodromy γ e).val.label = along h γ * e.val.label := by
  induction γ using _root_.Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨f,a⟩ := h.path γ
    rw [integrate h γ a,lift_value h γ e a]

def parallel (h : Flat c) : System X G where
  val p := along h p
  trans p q := by
    unfold along
    rw [IsCoveringMap.monodromy_trans_apply,action h q]
    rfl

end Jones.Arborescent.Pillow.Geometry.Holonomy
