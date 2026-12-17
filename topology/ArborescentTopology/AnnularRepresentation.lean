import ArborescentTopology.ReadBoundary

/-!
# Extending a representation and computing its peripheral values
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

def boundaryMap (C : TangleCover X A) : C(Torus,X) := ⟨_,C.embedding.continuous⟩

/-- Only the angular generator needs to agree on the seam. The new
transverse loop goes through both pieces, in path order. -/
theorem annular_range (s : LocalExtension X) (t : LocalExtension Y)
    (a : AtPort C true →* G) (b : AtPort D false →* G)
    (u : a (around C true) = b (around D false)) :
    ∃ c : AtPort (horizontal_sum C D) false →* G,
      c (across (horizontal_sum C D) false) = b (across D false) * a (across C true) ∧
      c (around (horizontal_sum C D) false) = a (around C true) ∧
      a.range ≤ c.range ∧ b.range ≤ c.range := by
  let P := attachments C D
  have := C.connected
  have := D.connected
  have := tube_extension.local_paths
  have m (p : FundamentalGroup Tube start) :
      a (FundamentalGroup.map (inlet P) start p) =
      b (FundamentalGroup.map (outlet P) start p) := by
    obtain ⟨k,rfl⟩ := annulus_word p
    rw [map_zpow,map_zpow]
    change a (around C true ^ k) = b (around D false ^ k)
    rw [map_zpow,map_zpow]
    exact congrArg (· ^ k) u
  obtain ⟨w,l,r⟩ := extend_loops P s t start a b m
  let f := (leftSide P).comp (boundaryMap C)
  let g := (rightSide P).comp (boundaryMap D)
  let h := boundaryMap (horizontal_sum C D)
  have x (p : FundamentalGroup Torus (side true start)) :
      (w.pullback f).val p.toPath = a (portMap C true p) := by
    change w.val (p.toPath.map ((leftSide P).comp (boundaryMap C))) = _
    rw [map_comp]
    exact l _
  have y (p : FundamentalGroup Torus (side false start)) :
      (w.pullback g).val p.toPath = b (portMap D false p) := by
    change w.val (p.toPath.map ((rightSide P).comp (boundaryMap D))) = _
    rw [map_comp]
    exact r _
  refine ⟨w.loops _,?_,?_,?_,?_⟩
  · exact (w.product f g h (outer_left C D) (outer_right C D) P.seam).trans
      (congrArg₂ (· * ·) (y _) (x _))
  · exact (w.longitudinal f h (outer_left C D)).trans (x _)
  · have j : h (side false start) = P.left (P.l start) :=
      (outer_left C D start).trans (congrArg (P.left ∘ C.port) (start_same false true))
    change a.range ≤ (w.loops (h (side false start))).range
    rw [j]
    rintro _ ⟨p,rfl⟩
    exact ⟨FundamentalGroup.map (leftSide P) _ p,l _⟩
  have j : h (side false start) = P.right (P.r start) :=
    ((outer_left C D start).trans (congrArg (P.left ∘ C.port) (start_same false true))).trans
      (P.seam start)
  change b.range ≤ (w.loops (h (side false start))).range
  rw [j]
  rintro _ ⟨p,rfl⟩
  exact ⟨FundamentalGroup.map (rightSide P) _ p,r _⟩

theorem annular_representation (s : LocalExtension X) (t : LocalExtension Y)
    (a : AtPort C true →* G) (b : AtPort D false →* G)
    (u : a (around C true) = b (around D false)) :
    ∃ c : AtPort (horizontal_sum C D) false →* G,
      c (across (horizontal_sum C D) false) = b (across D false) * a (across C true) ∧
      c (around (horizontal_sum C D) false) = a (around C true) := by
  obtain ⟨w,h,k,_⟩ := annular_range s t a b u
  exact ⟨w,h,k⟩

omit [CompactSpace X] [T2Space X] in
theorem port_injective (a : Function.Injective (portMap C false)) :
    Injects C.embedding.continuous := by
  have := torus_extension.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Torus)
  exact injects_at (side false start) a

end Jones.Arborescent.Pillow.Geometry.Holonomy
