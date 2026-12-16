import ArborescentTopology.LocalContractions

/-!
# The first abelian quotient of an arborescent branched double cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Raw.Laurent Three
attribute [local instance] Branched.two_pos

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem Cyclic.first [ConnectedSpace X] {i : Torus → X} {v : V} {n : ℤ}
    (h : Cyclic i v n) (k : Continuous i) (p : LocalExtension X) (x : X) :
    Nonempty (First X x ≃+ ZMod n.natAbs) := by
  have := p.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  obtain ⟨s⟩ := p.small_loops
  exact h.abelianization k s x

theorem interior_first {A : Set Ball} {C : TangleCover X A} {v : V}
    (h : Profile C.port v) (p : LocalExtension X) (x : X) :
    Nonempty (First X x ≃+ ℤ) := by
  have := C.connected
  exact h.cyclic.first C.embedding.continuous p x

theorem piece_first (d : Diagram) (h : Primitive d.raw.vec) (x : (Piece.diagram d).X) :
    Nonempty (First (Piece.diagram d).X x ≃+ ℤ) :=
  interior_first (diagram_profile d h) (diagram_extension d) x

variable {K : Set RoundThree} (P : Diagram.Presentation K)

theorem cover_local : LocallyContractibleSpace (closure P).Space ∧
    LocallyPathConnectedSpace (closure P).Space ∧ PathConnectedSpace (closure P).Space := by
  have := closure_connected P
  have := (closure_extension P).local_paths
  exact ⟨(closure_extension P).contractible,this,PathConnectedSpace.of_locallyPathConnectedSpace⟩

theorem cover_first (h : IsConnected K)
    (l : Primitive P.left.raw.vec) (r : Primitive P.right.raw.vec)
    (x : (closure P).Space) :
    Nonempty (First (closure P).Space x ≃+ ZMod (value P.coefficients).natAbs) := by
  have := closure_connected P
  exact (diagram_cyclic P h l r).first (splitting_continuous P) (closure_extension P) x

theorem cover_unit (h : IsConnected K) (u : V.UnitVal (value P.coefficients))
    (x : (closure P).Space) : Subsingleton (First (closure P).Space x) := by
  obtain ⟨a,b⟩ := unit_columns P h u
  have e := cover_first P h a b x
  have t : (value P.coefficients).natAbs = 1 := by rcases u with j|j <;> rw [j] <;> rfl
  rw [t] at e
  obtain ⟨f⟩ := e
  exact f.injective.subsingleton

theorem determinant_one (h : IsConnected K) (u : V.UnitVal (value P.coefficients)) :
    ∃ (p : (closure P).Space → RoundThree) (τ : (closure P).Space → (closure P).Space),
      BranchMap p τ K ∧ IsCoveringMap (Kᶜ.restrictPreimage p) ∧
      LocallyContractibleSpace (closure P).Space ∧ PathConnectedSpace (closure P).Space ∧
      ∀ x, Subsingleton (Group.Abelianization (FundamentalGroup (closure P).Space x)) := by
  obtain ⟨p,τ,b,t,_⟩ := constructed P
  exact ⟨p,τ,b,t,(cover_local P).1,(cover_local P).2.2,fun x =>
    ⟨fun a c => congrArg Additive.toMul ((cover_unit P h u x).elim (.ofMul a) (.ofMul c))⟩⟩

end Jones.Arborescent.Pillow.Geometry.Periods
