import ArborescentTopology.SeriesCounts

/-!
# The two boundary equations classify representations after closing a tangle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {A B : Set Ball}
    {C : TangleCover X A} {D : TangleCover Y B}

variable {G : Type} [Group G]

theorem filling_lift (s : LocalExtension X) (t : LocalExtension Y)
    (a : AtPort C false →* G) (b : AtPort D true →* G)
    (x : a (across C false) = (b (across D true))⁻¹)
    (y : a (around C false) = b (around D true)) :
    ∃ c : AtFilling C D →* G, c.comp (fillLeft C D) = a ∧ c.comp (fillRight C D) = b := by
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
  obtain ⟨c,l,r⟩ := extend_loops P s t o a (w.loops (P.r o)) e
  have d : ∀ p : Route (D.port (side true start)) (D.port (side true start)),
      c.val (p.map (rightSide P)) = w.val p := by
    rw [← fill_base C D]
    exact r
  exact ⟨c.loops _,MonoidHom.ext fun p => l p.toPath,MonoidHom.ext fun p =>
    (based_val _ _ c p).trans ((d p.toPath).trans (j p.toPath))⟩


abbrev CompatiblePair (C : TangleCover X A) (D : TangleCover Y B) (G : Type) [Group G] :=
  {z : (AtPort C false →* G) × (AtPort D true →* G) //
    z.1 (across C false) = z.2 (across D true)⁻¹ ∧ z.1 (around C false) = z.2 (around D true)}

def filling_choices (s : LocalExtension X) (t : LocalExtension Y) (C : TangleCover X A)
    (D : TangleCover Y B) (G : Type) [Group G] :
    (AtFilling C D →* G) ≃ CompatiblePair C D G := by
  obtain ⟨l,r,v⟩ := filling_data s t C D
  let f (h : AtFilling C D →* G) : CompatiblePair C D G :=
    ⟨(h.comp (fillLeft C D),h.comp (fillRight C D)),by
      simp only [MonoidHom.comp_apply,l,r,map_inv,and_self]⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    apply MonoidHom.ext
    apply v (a.eqLocus b)
    · rintro _ ⟨p,rfl⟩
      exact DFunLike.congr_fun (congrArg (fun z => z.val.1) e) p
    rintro _ ⟨p,rfl⟩
    exact DFunLike.congr_fun (congrArg (fun z => z.val.2) e) p
  rintro ⟨⟨a,b⟩,p,q⟩
  obtain ⟨c,m,n⟩ := filling_lift s t a b ((show a _ = b _ from p).trans (map_inv b _)) q
  exact ⟨c,Subtype.ext (Prod.ext m n)⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
