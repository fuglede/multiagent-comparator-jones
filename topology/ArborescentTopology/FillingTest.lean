import ArborescentTopology.ReducedTorus

/-!
# A representation test for simple connectivity of a filled manifold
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

omit [CompactSpace Y] [T2Space Y] in
theorem reflected (w : System Y G) (D : TangleCover Y B) (f : C(Torus,Y))
    (l : ∀ z, f (belt false z) = D.port (belt true z))
    (r : ∀ z, f (belt true z) = D.port (belt false z)) :
    (w.pullback f).val (horizontal false).toPath =
      (w.val (across D true).toPath)⁻¹ ∧
    (w.pullback f).val (vertical false).toPath = w.val (around D true).toPath := by
  constructor
  · change _ = ((w.pullback (boundaryMap D)).val (horizontal true).toPath)⁻¹
    rw [w.transverse,w.transverse,w.leg_eq (g := boundaryMap D) (k := true) (l := true) l,
      w.leg_eq (g := boundaryMap D) (k := true) (l := false) r,mul_inv_rev,inv_inv]
  apply w.same ((spin.map (side false).continuous).map f.continuous)
    ((spin.map (side true).continuous).map D.embedding.continuous)
  exact fun t => l (spin t)

/-- Under simple connectivity every representation of the left side that
agrees with one on the right, with the chart reflection, is trivial. -/
theorem filling_test (s : LocalExtension X) (t : LocalExtension Y)
    (k : SimplyConnectedSpace (filling C D).Space)
    (a : AtPort C false →* G) (b : AtPort D true →* G)
    (x : a (across C false) = (b (across D true))⁻¹)
    (y : a (around C false) = b (around D true)) (p : AtPort C false) :
    a p = 1 := by
  have := C.connected
  have := D.connected
  have := torus_extension.local_paths
  have := t.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Y)
  let P := filling C D
  let o := side false start
  obtain ⟨w,j⟩ := of_representation b
  obtain ⟨u,v⟩ := reflected w D (outlet P)
    (fun z => congrArg D.port (Direct.seam_belt false z))
    (fun z => congrArg D.port (Direct.seam_belt true z))
  let m := (w.loops (P.r o)).comp (FundamentalGroup.map (outlet P) o)
  have f : m (horizontal false) = a (across C false) :=
    u.trans ((congrArg Inv.inv (j _)).trans x.symm)
  have g : m (vertical false) = a (around C false) := v.trans ((j _).trans y.symm)
  have e (q : FundamentalGroup Torus o) :
      a (FundamentalGroup.map (inlet P) o q) = w.loops (P.r o) (FundamentalGroup.map (outlet P) o q) := by
    change a (portMap C false q) = m q
    obtain ⟨i,l,rfl⟩ := torus_word false q
    simp only [map_mul,map_zpow,f,g,across,around]
  obtain ⟨c,l,_⟩ := extend_loops P s t o a (w.loops (P.r o)) e
  have d := congrArg (c.loops (P.left (P.l o)))
    (Subsingleton.elim (FundamentalGroup.map (leftSide P) (P.l o) p) 1)
  exact (l p.toPath).symm.trans (d.trans (map_one (c.loops (P.left (P.l o)))))

end Jones.Arborescent.Pillow.Geometry.Holonomy
