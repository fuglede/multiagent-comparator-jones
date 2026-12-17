import ArborescentTopology.AnnularMaps

/-!
# Generators and both peripheral relations for a torus filling
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient
attribute [local instance] Branched.two_pos

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}

abbrev AtFilling (C : TangleCover X A) (D : TangleCover Y B) :=
  let P := filling C D
  FundamentalGroup P.Space (P.left (P.l (side false start)))

def fillLeft (C : TangleCover X A) (D : TangleCover Y B) :
    AtPort C false →* AtFilling C D :=
  FundamentalGroup.map (leftSide (filling C D)) _

theorem fill_base (C : TangleCover X A) (D : TangleCover Y B) :
    (filling C D).r (side false start) = D.port (side true start) :=
  congrArg D.port (Direct.seam_belt false start)

def fillRight (C : TangleCover X A) (D : TangleCover Y B) :
    AtPort D true →* AtFilling C D :=
  based (rightSide (filling C D)) (((filling C D).seam _).trans
    (congrArg (filling C D).right (fill_base C D)))

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem filling_data (s : LocalExtension X) (t : LocalExtension Y)
    (C : TangleCover X A) (D : TangleCover Y B) :
    fillLeft C D (across C false) = (fillRight C D (across D true))⁻¹ ∧
    fillLeft C D (around C false) = fillRight C D (around D true) ∧
    ∀ H : Subgroup (AtFilling C D), (fillLeft C D).range ≤ H → (fillRight C D).range ≤ H →
      ∀ p, p ∈ H := by
  let P := filling C D
  have q := cover_extension (filling_match C D) s t torus_extension
  have := filling_connected C D
  have := q.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.Space)
  obtain ⟨w,j⟩ := of_representation (MonoidHom.id (AtFilling C D))
  let L := w.pullback (leftSide P)
  let R := w.pullback (rightSide P)
  have l (p : AtPort C false) : L.val p.toPath = fillLeft C D p := j _
  have r (p : AtPort D true) : R.val p.toPath = fillRight C D p :=
    (based_val _ _ w p).symm.trans (j _)
  obtain ⟨a,b⟩ := port_relations C D w
  refine ⟨(l _).symm.trans (a.trans (congrArg Inv.inv (r _))),
    (l _).symm.trans (b.trans (r _)),?_⟩
  intro H h k p
  have u : LoopsIn L H (P.l (side false start)) :=
    fun a => h ⟨FundamentalGroup.fromPath a,(l _).symm⟩
  have v : LoopsIn R H (P.r (side false start)) := by
    apply Eq.mpr (congrArg (LoopsIn R H) (fill_base C D))
    exact fun a => k ⟨FundamentalGroup.fromPath a,(r _).symm⟩
  have := torus_extension.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Torus)
  have e := seam_generates P s t q (side false start) w H u v p.toPath
  exact (show w.val p.toPath = p from j _) ▸ e

omit [CompactSpace Y] [T2Space Y] in
theorem vertical_data (s : LocalExtension X) (C : TangleCover X A) (B : Cap ⟨0,1⟩) :
    fillLeft C B.cover (around C false) = 1 ∧ Function.Surjective (fillLeft C B.cover) := by
  have a : GeneratorAt B.cover true 0 :=
    solid_generator (Homeomorph.refl _) solid_extension B.profile true (.inl rfl)
  obtain ⟨h,k,l⟩ := filling_data s solid_extension C B.cover
  refine ⟨by rw [k,a.2,zpow_zero,map_one],?_⟩
  have e : fillRight C B.cover (across B.cover true) ∈ (fillLeft C B.cover).range :=
    (fillLeft C B.cover).range.inv_mem_iff.mp ⟨_,h⟩
  apply l _ le_rfl
  rintro _ ⟨p,rfl⟩
  obtain ⟨n,rfl⟩ := a.1 p
  rw [map_zpow]
  exact Subgroup.zpow_mem _ e n

omit [CompactSpace Y] [T2Space Y] in
theorem vertical_lift (s : LocalExtension X) (B : Cap ⟨0,1⟩)
    (a : AtPort C false →* G) (h : a (around C false) = 1) :
    ∃ b : AtFilling C B.cover →* G, ∀ p, b (fillLeft C B.cover p) = a p := by
  obtain ⟨z,l,r⟩ := cyclic_representation B.profile true (a (across C false))
  exact filling_range s solid_extension a z (by rw [l,zpow_neg,zpow_one,inv_inv])
    (by rw [r,zpow_zero,h])

end Jones.Arborescent.Pillow.Geometry.Holonomy
