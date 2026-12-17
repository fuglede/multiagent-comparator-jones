import ArborescentTopology.TrefoilGroup

/-!
# Trivial transport on a closed union when both restrictions are trivial
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [Group G] {c : Cochain X G} {f : X → G}

theorem Primitive.pullback (a : Primitive c f) {i : Y → X} (k : Continuous i) :
    Primitive (pull c i) (f ∘ i) :=
  fun y => (a (i y)).pullback k.continuousAt rfl

theorem Flat.pullback (a : Flat c) {i : Y → X} (k : Continuous i) :
    Flat (pull c i) := by
  intro y
  obtain ⟨g,m⟩ := a (i y)
  exact ⟨g ∘ i,(k.continuousAt.eventually m).mono fun _ e =>
    e.pullback k.continuousAt rfl⟩

theorem Flat.contract (h : Flat c) (F : C(I × Y,X))
    (p : X) (e : ∀ y, F (0,y) = p) :
    ∃ g, Primitive (pull c (fun y => F (1,y))) g := by
  let s : C(Y,Fibre c) := .const _ ⟨p,1⟩
  let H := (Fibre.cover h).liftHomotopy F s e
  have t := Fibre.primitive h H.continuous
  rw [(Fibre.cover h).liftHomotopy_lifts F s e] at t
  exact ⟨_,t.pullback (show Continuous (fun y : Y => ((1:I),y)) from
    continuous_const.prodMk continuous_id)⟩

theorem Primitive.vanish (p : Primitive c f) (h : Flat c) {x : X} (r : Route x x) :
    along h r = 1 := by
  induction r using _root_.Path.Homotopic.Quotient.ind with
  | mk r =>
    rw [integrate h r (p.pullback r.continuous)]
    simp

theorem System.identity (w : System X G) (s : Periods.Small X)
    [LocallyPathConnectedSpace X] {g} (a : Primitive (w.increment s) g)
    {x : X} (r : Route x x) : w.val r = 1 := by
  have j := w.restrict s (w.flat s) (ContinuousMap.id X)
    (fun _ => Eventually.of_forall fun _ => rfl) r
  rw [maps_id] at j
  exact j.symm.trans (a.vanish (w.flat s) r)

theorem simply_connected [CompactSpace X] [T2Space X] [PathConnectedSpace X] (s : Periods.LocalExtension X)
    (u : ∀ {H : Type} [Group H] {d : Cochain X H}, Flat d → ∃ g, Primitive d g) :
    SimplyConnectedSpace X := by
  have := s.local_paths
  obtain ⟨k⟩ := s.small_loops
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance,?_⟩
  intro x r
  obtain ⟨w,t⟩ := of_representation (MonoidHom.id (FundamentalGroup X x))
  obtain ⟨g,e⟩ := u (w.flat k)
  apply _root_.Path.Homotopic.Quotient.eq.mp
  exact congrArg FundamentalGroup.toPath
    ((t (.mk r)).symm.trans (w.identity k e _))

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]
    [ConnectedSpace Z] (P : Ports Z X Y)

theorem primitive_union {d : Cochain P.Space G} {l : X → G} {r : Y → G}
    (a : Primitive (pull d P.left) l) (b : Primitive (pull d P.right) r) :
    ∃ g, Primitive d g := by
  obtain ⟨o⟩ := (inferInstance : Nonempty Z)
  have i := a.pullback P.a.continuous
  have j := b.pullback P.b.continuous
  rw [Periods.overlap] at i
  let k := (l (P.l o))⁻¹ * r (P.r o)
  have t (z) : l (P.l z) * k = r (P.r z) := by
    have e : k = (l (P.l z))⁻¹ * r (P.r z) := i.compare j o z
    rw [e,mul_inv_cancel_left]
  let g := P.combine (f := fun x => l x * k) (g := r) t
  refine ⟨g,fun p => Periods.sewn_nhds P ?_ ?_⟩
  · rintro x rfl
    filter_upwards [(a x).right k] with u h
    exact h
  rintro y rfl
  filter_upwards [b y] with u h
  exact h

end Jones.Arborescent.Pillow.Geometry.Holonomy
