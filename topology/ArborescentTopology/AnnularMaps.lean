import ArborescentTopology.FreeFactors

/-!
# Two canonical maps on fundamental groups at the basepoint of an annular sum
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

def based (f : C(X,Y)) {x : X} {y : Y} (e : y = f x) :
    FundamentalGroup X x →* FundamentalGroup Y y := by
  subst y
  exact FundamentalGroup.map f x

theorem based_val (f : C(X,Y)) {x : X} {y : Y} (e : y = f x)
    (w : System Y G) (p : FundamentalGroup X x) :
    w.loops y (based f e p) = (w.pullback f).val p.toPath := by
  subst y
  rfl

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem sum_base (C : TangleCover X A) (D : TangleCover Y B) :
    (horizontal_sum C D).port (side false start) =
      (attachments C D).left (C.port (side true start)) :=
  (outer_left C D start).trans (congrArg ((attachments C D).left ∘ C.port)
    (start_same false true))

def annLeft (C : TangleCover X A) (D : TangleCover Y B) :
    AtPort C true →* AtPort (horizontal_sum C D) false :=
  based (leftSide (attachments C D)) (sum_base C D)

def annRight (C : TangleCover X A) (D : TangleCover Y B) :
    AtPort D false →* AtPort (horizontal_sum C D) false :=
  based (rightSide (attachments C D)) ((sum_base C D).trans ((attachments C D).seam start))

theorem annular_lift (s : LocalExtension X) (t : LocalExtension Y)
    (a : AtPort C true →* G) (b : AtPort D false →* G)
    (u : a (around C true) = b (around D false)) :
    ∃ c : AtPort (horizontal_sum C D) false →* G,
      (∀ p, c (annLeft C D p) = a p) ∧ (∀ p, c (annRight C D p) = b p) := by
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
    rw [map_zpow,map_zpow,u]
  obtain ⟨w,l,r⟩ := extend_loops P s t start a b m
  exact ⟨w.loops _,fun p => (based_val _ _ w p).trans (l _),
    fun p => (based_val _ _ w p).trans (r _)⟩

theorem annular_data (s : LocalExtension X) (t : LocalExtension Y)
    (C : TangleCover X A) (D : TangleCover Y B) :
    let U := horizontal_sum C D
    annLeft C D (around C true) = around U false ∧
    annRight C D (around D false) = around U false ∧
    across U false = annRight C D (across D false) * annLeft C D (across C true) ∧
    ∀ H : Subgroup (AtPort U false), (annLeft C D).range ≤ H → (annRight C D).range ≤ H →
      ∀ p, p ∈ H := by
  let P := attachments C D
  let U := horizontal_sum C D
  have q := cover_extension (attach_match C D) s t tube_extension
  have := U.connected
  have := q.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.Space)
  obtain ⟨w,j⟩ := of_representation (MonoidHom.id (AtPort U false))
  let L := w.pullback (leftSide P)
  let R := w.pullback (rightSide P)
  have l (p : AtPort C true) : L.val p.toPath = annLeft C D p :=
    (based_val _ _ w p).symm.trans (j _)
  have r (p : AtPort D false) : R.val p.toPath = annRight C D p :=
    (based_val _ _ w p).symm.trans (j _)
  have m : L.val (around C true).toPath = R.val (around D false).toPath :=
    w.same (((spin.map (side true).continuous).map C.embedding.continuous).map P.left_continuous)
      (((spin.map (side false).continuous).map D.embedding.continuous).map P.right_continuous)
      (fun z => P.seam (spin z))
  let f := (leftSide P).comp (boundaryMap C)
  let g := (rightSide P).comp (boundaryMap D)
  let h := boundaryMap U
  have a := w.longitudinal f h (outer_left C D)
  have b := w.product f g h (outer_left C D) (outer_right C D) P.seam
  simp only [System.pullback,f,g,map_comp] at a b
  have i : annLeft C D (around C true) = around U false :=
    (l _).symm.trans (a.symm.trans (j _))
  refine ⟨i,(r _).symm.trans (m.symm.trans ((l _).trans i)),?_,?_⟩
  · rw [← r,← l]
    exact (j _).symm.trans b
  intro H h₁ h₂ p
  have u : LoopsIn L H (P.l start) :=
    fun a => h₁ ⟨FundamentalGroup.fromPath a,(l _).symm⟩
  have v : LoopsIn R H (P.r start) :=
    fun a => h₂ ⟨FundamentalGroup.fromPath a,(r _).symm⟩
  have := tube_extension.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Tube)
  have e : LoopsIn w H (U.port (side false start)) := by
    apply Eq.mpr (congrArg (LoopsIn w H) (sum_base C D))
    exact seam_generates P s t q start w H u v
  exact (show w.val p.toPath = p from j _ ) ▸ e p.toPath

end Jones.Arborescent.Pillow.Geometry.Holonomy
