import ArborescentTopology.GroupOrder
import ArborescentTopology.TangleComparison

/-!
# Order for every basepoint, generator and presentation of an exterior
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]

theorem loop_equivalence [CompactSpace B] [T2Space B] [T2Space D] (e : B ≃ₜ D) (x : B) :
    Nonempty (FundamentalGroup B x ≃* FundamentalGroup D (e x)) := by
  let f : C(B,D) := ⟨e,e.continuous⟩
  have t : IsCoveringMapOn e Set.univ :=
    .of_isLocalHomeomorphOn e.continuous e.isLocalHomeomorph.isLocalHomeomorphOn
  have j : IsCoveringMap e := fun y => t y trivial
  refine ⟨MulEquiv.ofBijective (FundamentalGroup.map f x) ⟨?_,?_⟩⟩
  · intro p q h
    have a : p.toPath = q.toPath :=
      j.injective_path_homotopic_map x x (congrArg FundamentalGroup.toPath h)
    exact congrArg FundamentalGroup.fromPath a
  intro q
  obtain ⟨p,h⟩ := loop_onto e x q.toPath
  exact ⟨.of p,congrArg FundamentalGroup.fromPath h⟩

theorem all_orders [CompactSpace B] [T2Space B] [PathConnectedSpace B]
    (p : LocalExtension B) {c : Cochain B ℤ} (h : Closed c) (a : Generator h)
    [Module.Finite ℚ (H1 (Sheet c))] {j : ℚ} (t : Normalized (characteristic h) j) (x : B) :
    HasOrder (FundamentalGroup B x) (characteristic h) := by
  let u := AddEquiv.ofBijective _ (a x)
  obtain ⟨w,r⟩ := (a x).2 1
  obtain ⟨m,rfl⟩ := class_onto _ w
  let z : Sheet c := ⟨x,0⟩
  let F := dualAlexander p h a z
  have v := Module.Finite.equiv F
  refine ⟨⟨m,u,r⟩,v,?_⟩
  intro _ y d
  let k := evaluate h x (classOf y)
  have i : V.UnitVal k := d.unit u
  have e : (actionOne h k).charpoly = (operator _ (actBy y)).charpoly :=
    intertwines _ _ F (fun b => AddMonoidHom.ext (dual_conjugation p h a z k y rfl b))
  exact e.symm.trans (change_sign h t i)

variable {d : Diagram} {p q : ℚ[X]}

/-- The space has the indicated order, independent of the basepoint. -/
def OrderOf (B : Type) [TopologicalSpace B] (p : ℚ[X]) :=
  Nonempty B ∧ ∀ x : B, HasOrder (FundamentalGroup B x) p

theorem OrderOf.unique (h : OrderOf B p) (j : OrderOf B q) : p = q := by
  obtain ⟨x⟩ := h.1
  exact (h.2 x).unique (j.2 x)

theorem OrderOf.transport [CompactSpace B] [T2Space B] [T2Space D] (h : OrderOf B p)
    (e : B ≃ₜ D) : OrderOf D p := by
  obtain ⟨x⟩ := h.1
  refine ⟨⟨e x⟩,?_⟩
  intro y
  obtain ⟨w,rfl⟩ := e.surjective y
  obtain ⟨f⟩ := loop_equivalence e w
  exact (h.2 w).map f

def orderPoly (d : Diagram) (a : Primitive d.raw.vec) := polynomial d a 0 a.companion.choose

theorem diagram_order (a : Primitive d.raw.vec) :
    OrderOf (Piece.diagram d).X (orderPoly d a) := by
  obtain ⟨c,h,g,b,v⟩ := exterior_order d a 0 _ a.companion.choose_spec
  have t := jet d a 0 _ a.companion.choose_spec
  have := (Piece.diagram d).cover.connected
  have := (diagram_extension d).local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := (Piece.diagram d).X)
  rw [orderPoly,← v]
  rw [← v] at t
  exact ⟨inferInstance,all_orders (diagram_extension d) h g t⟩

theorem tangle_order [T2Space B] [CompactSpace B] {A : Set Ball} {C : TangleCover B A}
    (j : Charts.Axial C) (r : Ball.Relative A d.realize) (a : Primitive d.raw.vec) :
    OrderOf B (orderPoly d a) := by
  obtain ⟨e,_⟩ := Comparison.relative j (Charts.diagram_axial d) r
  exact (diagram_order a).transport e.symm

end Jones.Arborescent.Pillow.Geometry.Alexander
