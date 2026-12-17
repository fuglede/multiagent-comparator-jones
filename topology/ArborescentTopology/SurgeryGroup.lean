import ArborescentTopology.BinaryQuotient

/-!
# The fundamental group of the unit trefoil surgery is SL(2,5)
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Direct Periods
attribute [local instance] Branched.two_pos

theorem Binary.equivalence {G : Type} [Group G] {a b : G} (h : Binary a b)
    (f : G →* Five.Group5) (d : Function.Surjective f) : Nonempty (G ≃* Five.Group5) := by
  obtain ⟨k,u⟩ := h.bound
  have e : Nat.card G = Nat.card Five.Group5 :=
    le_antisymm (by rwa [Five.order]) (Nat.card_le_card_of_surjective _ d)
  let := Fintype.ofFinite G
  let := Fintype.ofFinite Five.Group5
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at e
  exact ⟨MulEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨d,e⟩)⟩

theorem triple_paths : PathConnectedSpace (tripleCover false).Space := by
  have : ConnectedSpace (tripleCover false).Space :=
    filling_connected (piece (pairBox false)).cover (piece (Extremal.five false)).cover
  have s := (profile (x := pairBox false) ⟨0,-1,rfl⟩).2
  have t := (profile (x := Extremal.five false) ⟨0,1,rfl⟩).2
  have : LocallyPathConnectedSpace (tripleCover false).Space :=
    (cover_extension (filling_match (piece (pairBox false)).cover
    (piece (Extremal.five false)).cover) s t torus_extension).local_paths
  exact PathConnectedSpace.of_locallyPathConnectedSpace

theorem triple_group (o : (tripleCover false).Space) :
    Nonempty (FundamentalGroup (tripleCover false).Space o ≃* Five.Group5) := by
  have := triple_paths
  obtain ⟨x,_,_,h⟩ := triple_binary
  obtain ⟨y,f,d⟩ := triple_surjective Five.binary
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y
  obtain ⟨g⟩ := h.equivalence (f.comp e.toMonoidHom) (d.comp e.surjective)
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected o x).trans g⟩

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]

theorem surgery_group (e : W ≃ₜ trefoilSurgery.Space) (x : W) :
    Nonempty (FundamentalGroup W x ≃* Five.Group5) ∧ Nat.card (FundamentalGroup W x) = 120 := by
  obtain ⟨f⟩ := surgery_cover
  obtain ⟨j⟩ := Alexander.loop_equivalence (e.trans f.symm) x
  obtain ⟨g⟩ := triple_group _
  exact ⟨⟨j.trans g⟩,(Nat.card_congr (j.trans g).toEquiv).trans Five.order⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
