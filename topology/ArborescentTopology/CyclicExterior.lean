import ArborescentTopology.CyclicLift

/-!
# The connected cover of a tangle exterior for integral abelianization
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Jones.Arborescent.Boundary (det)

variable {X : Type} [TopologicalSpace X] {c : Cochain X ℤ}

def Generator (h : Closed c) := ∀ x : X, Function.Bijective (evaluate h x)

theorem Generator.image (h : Closed c) (u : Generator h) (p : Sheet c) :
    (FundamentalGroup.map (projection c) p).range = commutator (FundamentalGroup X p.base) :=
  commutator_image h (u p.base).1 p.label

theorem Generator.connected [PathConnectedSpace X] (h : Closed c) (u : Generator h) :
    PathConnectedSpace (Sheet c) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact connected_lift h (u x).2

theorem Generator.deck_group [PathConnectedSpace X] (h : Closed c) (u : Generator h)
    (f : Sheet c → Sheet c) (a : Continuous f) (b : Sheet.base ∘ f = Sheet.base) :
    ∃! n : ℤ, f = ⇑(deck h n) := by
  have := Generator.connected h u
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact all_deck h x f a b

theorem onto_everywhere [PathConnectedSpace X] (h : Closed c) {x : X}
    (k : Function.Surjective (evaluate h x)) (y : X) : Function.Surjective (evaluate h y) := by
  have := connected_lift h k
  intro n
  obtain ⟨γ,e⟩ := (joined_iff h (⟨y,0⟩ : Sheet c) ⟨y,n⟩).mp
    (PathConnectedSpace.joined _ _)
  exact ⟨classOf (.of γ),(evaluate_class h _).trans (e.trans (sub_zero n))⟩

theorem trace_onto {i : Torus → X} {v : V} (k : Continuous i) (a : Primitive v)
    (h : Closed c) (e : Traces i v c (-1)) (z : Plane) :
    Function.Surjective (evaluate h (i (wrap z))) := by
  obtain ⟨m,r⟩ := a.companion
  intro n
  refine ⟨_,(cycle_inclusion k h e z (m.sign n)).trans ?_⟩
  simp only [det,V.sign,zsmul_eq_mul,Int.cast_id] at r ⊢
  linear_combination n * r

variable [CompactSpace X] [T2Space X] [ConnectedSpace X] {i : Torus → X} {v : V}

theorem generator (p : Profile i v) (k : Continuous i) (l : LocalExtension X)
    (h : Closed c) (e : Traces i v c (-1)) : Generator h := by
  have := l.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  exact fun x => ⟨p.row_injective k l h e x,onto_everywhere h (trace_onto k p.primitive h e 0) x⟩

theorem exterior (d : Diagram) (p : Primitive d.raw.vec) :
    ∃ c : Cochain (Piece.diagram d).X ℤ, ∃ h : Closed c,
      Generator h ∧ IsCoveringMap (projection c) ∧ PathConnectedSpace (Sheet c) ∧
      (∀ p : Sheet c, (FundamentalGroup.map (projection c) p).range =
        commutator (FundamentalGroup (Piece.diagram d).X p.base)) ∧
      (∀ f : Sheet c → Sheet c, Continuous f → Sheet.base ∘ f = Sheet.base →
        ∃! n : ℤ, f = ⇑(deck h n)) ∧
      ∀ z m, evaluate h ((Piece.diagram d).cover.port (wrap z))
        (induced (Piece.diagram d).cover.embedding.continuous _ (Periods.cycle z m)) =
        det m d.raw.vec := by
  have P := diagram_profile d p
  have k := (Piece.diagram d).cover.embedding.continuous
  have := (Piece.diagram d).cover.connected
  have := (diagram_extension d).local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := (Piece.diagram d).X)
  obtain ⟨c,h,e⟩ := P.extend (-1 : ℤ)
  have g := generator P k (diagram_extension d) h e
  refine ⟨c,h,g,Sheet.cover h,Generator.connected h g,Generator.image h g,
    Generator.deck_group h g,fun z m => ?_⟩
  rw [cycle_inclusion k h e,zsmul_eq_mul,Int.cast_id,det];ring

end Jones.Arborescent.Pillow.Geometry.Alexander
