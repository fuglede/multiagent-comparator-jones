import ArborescentTopology.FlatZero

/-!
# Normal generation by the annulus core descends through a horizontal sum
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

/-- Killing the angular loop kills the whole exterior group. -/
def Generated (C : TangleCover X A) (i : Bool) :=
  ∀ {H : Type} [Group H] (a : AtPort C i →* H),
    a (around C i) = 1 → ∀ p, a p = 1

theorem generated_of_simple (s : LocalExtension X) (t : LocalExtension Y)
    (u : Profile D.port ⟨0,1⟩) (k : SimplyConnectedSpace (filling C D).Space) :
    Generated C false := by
  intro H _ a e
  obtain ⟨b,x,y⟩ := cyclic_representation u true (a (across C false))
  exact filling_test s t k a b (by rw [x,zpow_neg,zpow_one,inv_inv]) (by rw [e,y,zpow_zero])

theorem generated_restrict (s : LocalExtension X) (t : LocalExtension Y)
    (k : Generated (horizontal_sum C D) false)
    (a : AtPort C true →* G) (b : AtPort D false →* G)
    (u : a (around C true) = 1) (v : b (around D false) = 1) :
    (∀ p, a p = 1) ∧ (∀ p, b p = 1) := by
  let P := attachments C D
  have := C.connected
  have := D.connected
  have := tube_extension.local_paths
  have := (horizontal_sum C D).connected
  have := (cover_extension (attach_match C D) s t tube_extension).local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.Space)
  have m (p : FundamentalGroup Tube start) :
      a (FundamentalGroup.map (inlet P) start p) =
      b (FundamentalGroup.map (outlet P) start p) := by
    obtain ⟨i,rfl⟩ := annulus_word p
    rw [map_zpow,map_zpow]
    change a (around C true ^ i) = b (around D false ^ i)
    rw [map_zpow,map_zpow,u,v]
  obtain ⟨w,l,r⟩ := extend_loops P s t start a b m
  let f := (leftSide P).comp (boundaryMap C)
  let h := boundaryMap (horizontal_sum C D)
  let o := h (side false start)
  have e : w.loops o (around (horizontal_sum C D) false) = 1 := by
    refine (w.longitudinal f h (outer_left C D)).trans ?_
    change w.val ((vertical true).toPath.map ((leftSide P).comp (boundaryMap C))) = 1
    rw [map_comp]
    exact (l _).trans u
  have d (p : Route o o) : w.val p = 1 := k (w.loops o) e (.of p)
  exact ⟨fun p => (l p.toPath).symm.trans (w.shift d _),
    fun p => (r p.toPath).symm.trans (w.shift d _)⟩

theorem Generated.parts (s : LocalExtension X) (t : LocalExtension Y)
    (k : Generated (horizontal_sum C D) false) :
    Generated C true ∧ Generated D false :=
  ⟨fun a u => (generated_restrict s t k a 1 u rfl).1,
   fun b v => (generated_restrict s t k 1 b rfl v).2⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
